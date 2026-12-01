# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy>=1.26", "sympy>=1.12"]
# ///
"""Independently verify the TSC net's piecewise distance and coordination series.

Run with uv run --script verify_distance.py. Supply OEIS's b033616.txt as an optional
argument to cross-check its published coefficients. Read edges and fan.json
beside this file. No floating-point geometry or inferred recurrences are used.
"""
import json
import sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
K = 2
ROOT = 0                         # zero-based quotient vertex label
N_STATES = 96


def check(condition, message):
    if not condition:
        raise ValueError(message)


def grid_indices(xyz, shape):
    return np.ravel_multi_index(xyz.T, shape)


def load_graph():
    edges = np.loadtxt(HERE / "edges", dtype=np.int64)
    adjacency = [[] for _ in range(N_STATES)]
    for a, b, *direction in edges.tolist():
        adjacency[a - 1].append((b - 1, tuple(direction)))
        adjacency[b - 1].append((a - 1, tuple(-d for d in direction)))
    check(len(edges) == 192 and all(len(n) == 4 for n in adjacency), "not the 4-regular 96-state graph")
    return adjacency


def finite_quotient_distances(adjacency, radius):
    # This temporary torus supplies candidate integers. Even if it admitted a
    # shorter path than the infinite graph, the independent Bellman test below
    # would detect incorrect distances. No shortest-path boundary estimate is used.
    shape = tuple(2 * radius + 1)
    n_cells = int(np.prod(shape))
    coordinates = np.stack(np.unravel_index(np.arange(n_cells), shape), axis=1)
    steps = sorted({step for row in adjacency for _, step in row})
    motions = np.array([[steps.index(step) for _, step in row] for row in adjacency])
    types = np.array([[n for n, _ in row] for row in adjacency])
    moved = np.stack([grid_indices((coordinates + d) % shape, shape) for d in steps])
    unseen = np.iinfo(np.int16).max
    labels = np.full(n_cells * N_STATES, unseen, dtype=np.int16)
    origin = np.ravel_multi_index(tuple(radius), shape) * N_STATES + ROOT
    front = np.array([origin])
    labels[front] = 0
    depth = 0
    while front.size:
        cells, states = np.divmod(front, N_STATES)
        neighbors = N_STATES * moved[motions[states], cells[:, None]] + types[states]
        front = np.unique(neighbors[labels[neighbors] == unseen])
        depth += 1
        check(depth < unseen, "temporary distance overflow")
        labels[front] = depth
    check(np.all(labels != unseen), "quotient torus disconnected")
    return labels.reshape(n_cells, N_STATES), shape


def project_grid(adjacency):
    f = json.loads((HERE / "fan.json").read_text())
    rays = np.array([v["v"] for v in f["rays"]], dtype=np.int64)
    lengths = np.array([v["l"] for v in f["rays"]], dtype=np.int64)
    tri = np.array(f["triangles"])
    check(f["root_zero_based"] == ROOT and np.all(lengths > 0), "incorrect root or nonpositive length")
    vectors = rays[tri]
    dual = np.cross(np.roll(vectors, -1, axis=1), np.roll(vectors, -2, axis=1))
    determinant = np.sum(vectors[:, 0, :] * dual[:, 0, :], axis=1)
    check(np.all(determinant > 0), "triangle not positively oriented")

    # Check that adjacent triangles are sewn consistently. verify_fan.py
    # additionally checks all pairwise intersections over the rationals.
    wall = Counter((int(i), int(j)) for cone in tri for i, j in zip(cone, np.roll(cone, -1)))
    check(all(v == 1 and wall[b, a] == 1 for (a, b), v in wall.items()), "unpaired oriented wall")
    generic = np.array([1, 17, 157])
    test = dual @ generic
    check(np.all(test != 0) and np.sum(np.all(test > 0, axis=1)) == 1, "incorrect covering degree")
    displacements = np.unique(np.array([d for row in adjacency for _, d in row]), axis=0)
    # Bounds use ceilings on each rational edge variation; taking the maximum
    # before or after the ceiling gives the same integer.
    variations = np.max(np.abs(dual @ displacements.T), axis=2)
    upper = (variations + determinant[:, None] - 1) // determinant[:, None]
    delta = np.zeros(len(rays), dtype=np.int64)
    np.maximum.at(delta, tri, upper)
    cap = K + 1 + delta
    # Derive symmetric boxes directly from the extreme vertices of every
    # clipped parallelepiped. No grid dimensions are imported from another run.
    def radius(max_coord):
        corners = np.array(list(product([0, 1], repeat=3)))
        return np.max(np.abs(corners @ (vectors * max_coord[tri, None])), axis=(0, 1))

    base_r = radius(np.full(len(rays), K))
    offsets = np.max(np.abs(displacements), axis=0)
    test_r = radius(cap) + offsets
    shape = tuple(2 * test_r + 1)
    xyz = np.stack(np.unravel_index(np.arange(int(np.prod(shape))), shape), axis=1) - test_r
    n = xyz.shape[0]
    base = np.full((n, 3), -9999, dtype=np.int64)
    extra = np.full(n, -1, dtype=np.int64)
    interior = np.zeros(n, dtype=bool)
    active_lengths = np.zeros((n, 3), dtype=np.int64)
    # Deliberately process cones in reverse order and check every boundary tie.
    for i in reversed(range(len(tri))):
        numer = xyz @ dual[i].T
        covered = np.flatnonzero(np.all(numer >= 0, axis=1))
        numer = numer[covered]
        den = determinant[i]
        ids = tri[i]
        subtract = np.maximum(0, (numer + den - 1) // den - K)
        target = xyz[covered] - subtract @ rays[ids]
        cost = subtract @ lengths[ids]
        inside = np.all(numer <= cap[ids] * den, axis=1)
        weights = np.sort(np.where(numer > (K - 1) * den, lengths[ids], 0), axis=1)
        seen = extra[covered] >= 0
        if np.any(seen):
            old = covered[seen]
            check(np.array_equal(base[old], target[seen]) and np.array_equal(extra[old], cost[seen])
                  and np.array_equal(interior[old], inside[seen])
                  and np.array_equal(active_lengths[old], weights[seen]), "inconsistent cone on wall")
        base[covered], extra[covered] = target, cost
        interior[covered], active_lengths[covered] = inside, weights
    check(np.all(extra >= 0) and np.all(np.abs(base) <= base_r), "uncovered point or outlying base")
    torus_radius = base_r + 6
    labels, torus_shape = finite_quotient_distances(adjacency, torus_radius)
    base_id = grid_indices(base + torus_radius, torus_shape)
    required = np.flatnonzero(interior)
    origin = np.ravel_multi_index(tuple(test_r), shape)
    for state, nbr in enumerate(adjacency):
        value = labels[base_id[required], state] + extra[required]
        options = []
        for dest, step in nbr:
            j = grid_indices(xyz[required] + step + test_r, shape)
            options.append(labels[base_id[j], dest] + extra[j] + 1)
        best = np.min(options, axis=0)
        root = (required == origin) & (state == ROOT)
        check(np.all(value[root] == 0) and np.all(best[root] > 0)
              and np.all(value[~root] > 0) and np.array_equal(best[~root], value[~root]),
              f"Bellman failure in state {state}")
    counts = Counter()
    for j in np.flatnonzero(extra == 0):
        active = tuple(x for x in active_lengths[j] if x)
        for d, c in zip(*np.unique(labels[base_id[j]], return_counts=True)):
            counts[active, int(d)] += int(c)
    return counts, len(required) * N_STATES


def rational_series(counts):
    z = sp.Symbol("z")
    grouped = defaultdict(dict)
    for (weights, distance), count in counts.items():
        grouped[weights][(distance,)] = count
    denominator, terms = sp.Poly(1, z, domain=sp.ZZ), []
    for weights, coeffs in grouped.items():
        den = sp.Poly.from_list([1], gens=z, domain=sp.ZZ)
        for k in weights:
            den *= sp.Poly(1 - z**int(k), z, domain=sp.ZZ)
        poly = sp.Poly.from_dict(coeffs, gens=z, domain=sp.ZZ)
        terms.append((poly, den))
        denominator = sp.lcm(denominator, den)
    numerator = sum(p * (denominator // d) for p, d in terms)
    g = sp.gcd(numerator, denominator)
    a, b = numerator // g, denominator // g
    if b.nth(0) < 0:
        a, b = -a, -b
    check(b.nth(0) == 1, "unexpected leading normalization")
    return a, b


def main():
    counts, tested = project_grid(load_graph())
    a, b = rational_series(counts)
    print(f"verified {tested:,} Bellman equations, {len(counts)} histogram entries")
    print("numerator", [int(a.nth(i)) for i in range(a.degree() + 1)])
    print("denominator", [int(b.nth(i)) for i in range(b.degree() + 1)])
    print("factorization", sp.factor_list(b.as_expr()))
    expected_p = [1, 2, 3, 5, 7, 10, 14, 18, 21, 23, 24, 24, 24, 24, 23, 21, 18, 14, 10, 7, 5, 3, 2, 1]
    expected_q = [1, -2, 2, -1, 0, 0, 1, -3, 4, -4, 2, 0, 0, -2, 4, -4, 3, -1, 0, 0, 1, -2, 2, -1]
    check([a.nth(i) for i in range(a.degree()+1)] == expected_p, "Barker numerator mismatch")
    check([b.nth(i) for i in range(b.degree()+1)] == expected_q, "Barker denominator mismatch")
    print(f"matched Barker GF; {sum(counts.values()) // N_STATES} anchors; {len(set(k for k,d in counts))} groups")
    for arg in sys.argv[1:]:
        terms = {}
        for ln in Path(arg).read_text().splitlines():
            if ln.strip() and not ln.lstrip().startswith("#"):
                i, v = map(int, ln.split())
                terms[i] = v
        check(sorted(terms) == list(range(len(terms))), "nonconsecutive coefficient indices")
        for i in terms:
            c = sum(int(b.nth(j)) * terms[i - j] for j in range(min(i, b.degree()) + 1))
            check(c == a.nth(i), f"coefficient mismatch at {i}")
        print(f"matched all {len(terms)} coefficients from {Path(arg).name}")


if __name__ == "__main__":
    main()
