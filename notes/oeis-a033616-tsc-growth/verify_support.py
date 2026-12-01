# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy>=1.26"]
# ///
"""Prove the TSC distance formula using supporting affine functions and short paths.

Run verify_fan.py once for the exact fan incidence checks. Then run this file with
uv run --script verify_support.py. The optional --dump DIR exports the integer
certificates used in the computation. It does not need a table of graph distances.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def polmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out


def ray_factors(weights):
    value = [1]
    for w in weights:
        value = polmul(value, [1] + [0]*(w-1) + [-1])
    return value


def main(out):
    fan = json.loads((HERE / "fan.json").read_text())
    rays = np.array([r["v"] for r in fan["rays"]], dtype=np.int64)
    lengths = np.array([r["l"] for r in fan["rays"]], dtype=np.int64)
    triangles = np.array(fan["triangles"])
    v = rays[triangles]
    dual = np.cross(np.roll(v, -1, axis=1), np.roll(v, -2, axis=1))
    identity = np.eye(3, dtype=np.int64)
    require(np.all(dual @ np.swapaxes(v, 1, 2) == identity), "non-unimodular cone")
    gradients = np.einsum("cij,ci->cj", dual, lengths[triangles])
    incidences = gradients @ rays.T == lengths
    require(np.all(gradients @ rays.T <= lengths), "inconsistent ray slopes")

    directed = []
    for row in (HERE / "edges").read_text().splitlines():
        a, b, x, y, z = map(int, row.split())
        directed.extend([(a-1,b-1,x,y,z), (b-1,a-1,-x,-y,-z)])
    nbr = [[] for _ in range(96)]
    for s, t, x, y, z in sorted(directed):
        nbr[s].append((t,x,y,z))
    require(all(len(row) == 4 for row in nbr), "bad quotient degree")
    u, w, *steps = np.array(directed).T
    increments = 1 - np.array(steps).T @ gradients.T

    # Each column is a feasible potential for the edge-reweighted quotient.
    # Rechecking the inequalities suffices independently of how they were found.
    potentials = np.full((96,len(triangles)), 10**6, dtype=np.int64)
    potentials[0] = 0
    for _ in range(96):
        old = potentials.copy()
        np.minimum.at(potentials, w, potentials[u] + increments)
        if np.array_equal(old, potentials):
            break
    require(np.all(potentials[0] == 0), "wrong normalized origin potential")
    require(np.all(potentials[w] <= potentials[u] + increments), "edge inequality failed")

    @cache
    def distances(p):
        return np.max(potentials + gradients @ p, axis=1)

    anchors = {}
    for c, tri in enumerate(triangles):
        for digits in product(range(3), repeat=3):
            p = tuple(map(int, digits @ v[c]))
            free = tuple(sorted(int(i) for i,n in zip(tri,digits) if n==2))
            require(anchors.setdefault(p, free) == free, "inconsistent anchor on common face")
    hist = Counter()
    faces = {}
    for p, free in sorted(anchors.items()):
        vals = potentials + gradients @ p
        upper = distances(p)
        allowed = np.all(incidences[:,list(free)], axis=1)
        match = (vals == upper[:,None]) & allowed
        require(np.all(np.any(match, axis=1)), "anchor has no common tight supporting facet")
        faces[p] = np.argmax(match, axis=1).tolist()
        ws = tuple(sorted(int(lengths[i]) for i in free))
        hist.update((ws,int(d)) for d in upper)

    # At the finite anchors certify upper bounds by descending actual graph edges.
    # Prefer vertices already present. Append an auxiliary vertex only when all
    # suitable predecessors lie outside the current set. Since the labels strictly
    # decrease, the finite certificate proves existence of an actual walk to zero.
    required = {(p,s) for p in anchors for s in range(96)}
    agenda = sorted(required)
    trees = {}
    for p,s in agenda:
        d = int(distances(p)[s])
        if d == 0:
            require((p,s) == ((0,0,0),0), "spurious zero")
            continue
        require(d > 0, "negative anchor distance")
        new = None
        for t, x, y, z in nbr[s]:
            q = p[0]+x,p[1]+y,p[2]+z
            if distances(q)[t] != d-1:
                continue
            if (q,t) in required:
                new = q,t
                break
            if new is None:
                new = q,t
        require(new is not None, f"no descent from {p} label {s}")
        trees[p,s] = new
        if new not in required:
            required.add(new)
            agenda.append(new)
    loops = []
    for ray, cost in zip(rays, lengths):
        p = tuple(map(int, ray)); st = 0
        require(p in anchors and distances(p)[0] == cost, "extreme-ray length mismatch")
        route = [(p,st)]
        while (p,st) != ((0,0,0),0):
            p, st = trees[p,st]
            route.append((p,st))
        require(len(route)-1 == cost, "extreme-ray walk size mismatch")
        loops.append(list(reversed(route)))

    # Cross-multiply the independent chart numerator counts against Irvine's
    # historic fraction, using integer polynomials represented as coefficient lists.
    groups = sorted({ws for ws,d in hist})
    factors = sorted(x for ws in groups for x in ws)
    maximum = {x:max(ws.count(x) for ws in groups) for x in set(factors)}
    factors = sorted(x for x,n in maximum.items() for _ in range(n))
    numerator = [0]
    for ws in groups:
        degrees = {d:n for (weights,d),n in hist.items() if weights==ws}
        coeff = [degrees.get(k,0) for k in range(max(degrees)+1)]
        rest = factors.copy()
        for weight in ws:
            rest.remove(weight)
        term = polmul(coeff,ray_factors(rest))
        numerator += [0]*max(0,len(term)-len(numerator))
        for i,vv in enumerate(term):
            numerator[i] += vv
    historical = [1,4,9,16,25,37,53,73,95,115,130,139,143,144,
                  143,139,130,115,95,73,53,37,25,16,9,4,1]
    def trim(a):
        while a and a[-1]==0:
            a.pop()
        return a
    require(trim(polmul(numerator, ray_factors([7,9,10]))) ==
            trim(polmul(historical, ray_factors(factors))), "historical GF mismatch")

    print(f"{len(triangles)} supporting gradients; {len(directed)*len(triangles):,} directed edge inequalities")
    print(f"{len(anchors):,} anchors; {len(anchors)*96:,} tight chart-label witnesses")
    print(f"{len(required):,} descending-path vertices including {len(required)-len(anchors)*96:,} auxiliary vertices")
    print(f"{len(loops)} origin-label translation walks; {len(groups)} weight groups; {len(hist)} histogram coefficients")
    print("exact integer polynomial identity with the TSC T1 generating function")
    if out:
        out.mkdir(parents=True,exist_ok=True)
        (out/"gradients.json").write_text(json.dumps(gradients.tolist()))
        (out/"potentials-by-state.json").write_text(json.dumps(potentials.tolist()))
        (out/"tight-facets.json").write_text(json.dumps([[*p,vs] for p,vs in sorted(faces.items())]))
        (out/"ray-walks.json").write_text(json.dumps(loops))
        (out/"descent.tsv").write_text("".join(f"{p[0]} {p[1]} {p[2]} {s} {distances(p)[s]} {q[0]} {q[1]} {q[2]} {t}\n" for (p,s),(q,t) in sorted(trees.items())))


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--dump",type=Path)
    main(args.parse_args().dump)
