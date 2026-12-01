"""Check the three-dimensional fan and TSC quotient with exact integer arithmetic.

Run with Python 3: python verify_fan.py [PR-140808-statement.lean].
Read edges and fan.json beside this script. The statement is optional.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import json, sys

base = Path(__file__).resolve().parent
data = json.loads((base / "fan.json").read_text())
rays = [tuple(r["v"]) for r in data["rays"]]
lengths = [r["l"] for r in data["rays"]]
triangles = [tuple(t) for t in data["triangles"]]
edges = [tuple(map(int, s.split())) for s in (base / "edges").read_text().splitlines()]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def cross(a, b):
    return a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]

def primitive(v):
    g = gcd(*v)
    return tuple(t//g for t in v) if g else tuple(v)

def neg(v):
    return tuple(-x for x in v)

def require(ok, message):
    if not ok:
        raise ValueError(message)

require(len(rays)==50 and len(triangles)==96, "unexpected dimensions")
directions = [primitive(r) for r in rays]
require(len(set(directions))==len(directions), "duplicate ray direction")
require(all(l>0 for l in lengths), "nonpositive cost")
require(len({tuple(sorted(t)) for t in triangles})==len(triangles), "duplicate cone")
require(all(len(t)==3 and len(set(t))==3 and all(0<=i<len(rays) for i in t) for t in triangles), "bad indices")

dual=[]
incidence=defaultdict(list)
faces=defaultdict(set)
for k,t in enumerate(triangles):
    a,b,c = (rays[i] for i in t)
    normals=(cross(b,c),cross(c,a),cross(a,b))
    det=dot(a,normals[0])
    require(det==1, "non-unimodular or negative orientation")
    for i,j in zip(t, t[1:]+t[:1]):
        incidence[tuple(sorted((i,j)))].append((i,j))
    dual.append(normals)
    u=tuple(sum(lengths[i]*n[j] for i,n in zip(t,normals)) for j in range(3))
    facet=primitive((*neg(u),det))
    require(all(dot(facet,(*r,l))>=0 for r,l in zip(rays,lengths)), "triangle is not supporting")
    faces[facet].add(frozenset(t))
require(all(len(d)==2 and d[0]==d[1][::-1] for d in incidence.values()), "unpaired or misoriented face")
require(len(rays)-len(incidence)+len(triangles)==2, "Euler count")
require(len(faces)==96, "unexpected number of supporting planes")
claimed={tuple(f['normal']):{frozenset(t) for t in f['triangles']} for f in data['facets']}
require(claimed==dict(faces), "declared supporting face mismatch")

# The common cone is pointed. Every one of its extreme rays is a signed
# cross product of two independent active bounding planes, including when the
# common cone is lower-dimensional. Check the entire intersection this way.
pair_count = 0
for i,j in combinations(range(len(triangles)),2):
    planes=dual[i]+dual[j]
    expected={directions[u] for u in set(triangles[i]) & set(triangles[j])}
    observed=set()
    for a,b in combinations(planes,2):
        v=primitive(cross(a,b))
        if v==(0,0,0): continue
        for w in (v,neg(v)):
            if all(dot(w,n)>=0 for n in planes):
                observed.add(w)
    require(observed==expected,f"cones {i} and {j} overlap improperly")
    pair_count += 1

# A finite pure fan in R^3 with two opposite-side neighbors at each
# codimension-one face covers R^3. Otherwise a generic segment from its
# interior to a point in the open complement would leave through one such
# face, avoiding the finite union of lower-dimensional strata.
degree=Counter(i for a,b,*t in edges for i in (a,b))
require(len(edges)==192 and degree==Counter({s:4 for s in range(1,97)}),"incorrect TSC quotient")
if len(sys.argv)>1:
    import ast
    declaration=Path(sys.argv[1]).read_text().split("def adj :",1)[1].split("/-- The neighbours",1)[0]
    rows=[ast.literal_eval(line.strip().removesuffix(",").removesuffix("]") + "]")
          for line in declaration.replace("]]", "]").splitlines() if line.strip().startswith("[(")]
    require(len(rows)==96, "missing graph rows in supplied statement")
    expected=[set() for _ in rows]
    for u,v,x,y,z in edges:
        expected[u-1].add((x,y,z,v-1))
        expected[v-1].add((-x,-y,-z,u-1))
    require(all(len(row)==4 and set(row)==nbr for row,nbr in zip(rows,expected)),
            "graph disagrees with the supplied Lean declaration")
    print("matched all 384 directed neighbors against the supplied statement")
print(f"fan verified: {len(rays)} rays, {len(incidence)} paired walls, {len(triangles)} cones, {len(faces)} supporting facets, {pair_count} exact pair intersections")
print(f"quotient verified: {len(degree)} states of degree four, {len(edges)} unoriented voltage edges")
