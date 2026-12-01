"""Independent source-data and exact-polynomial audit of the TSC certificate.

Usage: python independent_series.py PACKAGE ORIGINAL_STATEMENT OEIS_SEQ
The bounded integer Bellman checker is reused after mathematical review;
its adjacency input is independently parsed from the pinned source statement.
The common-denominator computation below uses plain Python integer lists.
"""
import ast
from collections import Counter, defaultdict
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import sympy as sp

package, statement, oeis = map(Path, sys.argv[1:4])
text = statement.read_text()
table = text.split("def adj :", 1)[1].split("/-- The neighbours of a vertex", 1)[0]
rows = []
for line in table.splitlines()[1:]:
    line = line.strip().rstrip(",")
    if line.startswith("[("):
        if line.endswith("]]"):
            line = line[:-1]
        rows.append(ast.literal_eval(line))
assert len(rows) == 96 and all(len(row) == 4 for row in rows)
adjacency = [[(j, (x, y, z)) for x, y, z, j in row] for row in rows]
directed = {(i, j, step) for i, row in enumerate(adjacency) for j, step in row}
assert len(directed) == 384
assert all((j, i, tuple(-v for v in step)) in directed for i, j, step in directed)
expected = set()
for line in (package / "edges").read_text().splitlines():
    i, j, x, y, z = map(int, line.split())
    expected.add((i - 1, j - 1, (x, y, z)))
    expected.add((j - 1, i - 1, (-x, -y, -z)))
assert directed == expected

spec = importlib.util.spec_from_file_location("tsc_checker", package / "verify_distance.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
counts, tested = checker.project_grid(adjacency)

def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p

def add(a, b):
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))])

def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return trim(r)

def factors(ds):
    p = [1]
    for cost, multiplicity in sorted(ds.items()):
        assert cost > 0
        for _ in range(multiplicity):
            p = mul(p, [1] + [0] * (cost - 1) + [-1])
    return p

groups = defaultdict(dict)
all_factors = Counter()
for (weights, distance), count in counts.items():
    groups[weights][distance] = count
    all_factors |= Counter(weights)
D = factors(all_factors)
P = [0]
for weights, terms in groups.items():
    p = [terms.get(i, 0) for i in range(max(terms) + 1)]
    P = add(P, mul(p, factors(all_factors - Counter(weights))))

source = oeis.read_text()
gfline = next(line for line in source.splitlines() if "G.f.:" in line)
expression = gfline.split("G.f.:", 1)[1].split(". -", 1)[0].strip()
assert re.fullmatch(r"[0-9x*+\-^()/\s]+", expression)
x, n = sp.symbols("x n")
bp, bq = sp.fraction(sp.cancel(sp.sympify(expression.replace("^", "**"))))
def coefficients(poly):
    p = sp.Poly(poly, x, domain=sp.ZZ)
    return [int(p.nth(i)) for i in range(p.degree() + 1)]
BP, BQ = coefficients(bp), coefficients(bq)
if BQ[0] == -1:
    BP, BQ = [-a for a in BP], [-a for a in BQ]
    bp, bq = -bp, -bq
assert BQ[0] == 1
cross = add(mul(P, BQ), [-a for a in mul(BP, D)])
assert cross == [0], "independent common-denominator series differs from OEIS"

# Compare every symbolic coefficient of the source's order-21 recurrence.
recurrence = source.split("0 =", 1)[1].split(", with", 1)[0]
recurrence = " ".join(re.sub(r"%F A033616\s*", "", line) for line in recurrence.splitlines())
terms = re.findall(r"\(([^()]*)\)\s*\*\s*a\(n(?:\s*\+\s*(\d+))?\)", recurrence)
assert len(terms) == 22
R = sp.Poly(sp.prod(sp.cyclotomic_poly(j, x) for j in (5, 7, 9, 10)), x)
assert R.degree() == 20 and coefficients(R.as_expr()) == coefficients(x**20 * R.as_expr().subs(x, 1/x))
assert sp.expand(bq - (1 - x)**3 * R.as_expr()) == 0
A = 38*n**2 + 760*n + 4553
S = sum(sp.Integer(c) * (n + 22 - j) * (n + 21 - j) / 2 for j, c in enumerate(BP))
assert sp.expand(S - 4*A) == 0
for coefficient, index in terms:
    assert re.fullmatch(r"[0-9n*+\-^\s]+", coefficient)
    j = int(index or 0)
    literal = sp.sympify(coefficient.replace("^", "**"))
    derived = n * (A * (R.nth(j - 1) if j else 0) - A.subs(n, n + 1) * R.nth(j))
    assert sp.expand(literal - derived) == 0, j

published = []
for line in source.splitlines():
    if re.match(r"%[STU] A033616 ", line):
        published += [int(t) for t in line.split(" ", 2)[2].strip(",").split(",")]
series = []
for i in range(len(published)):
    series.append((BP[i] if i < len(BP) else 0) - sum(BQ[j]*series[i-j]
                   for j in range(1, min(i, len(BQ)-1)+1)))
assert series == published

out = {
    "directed_neighbors_from_primary_statement": len(directed),
    "bellman_equations": tested, "anchors": sum(counts.values()) // 96,
    "groups": len(groups), "nonzero_histogram_entries": len(counts),
    "integer_common_denominator_degree": len(D)-1,
    "integer_common_numerator_degree": len(P)-1,
    "cross_product_coefficients": cross,
    "Barker_P": BP, "Barker_Q": BQ,
    "symbolic_recurrence_coefficients_verified": len(terms),
    "R_degree": int(R.degree()), "S_polynomial": str(sp.expand(S)),
    "independently_fetched_OEIS_initial_terms_verified": len(published),
    "input_sha256": {name: hashlib.sha256(p.read_bytes()).hexdigest() for name, p in {
        "original-statement.lean": statement, "oeis.seq": oeis,
        "fan.json": package/'fan.json', "edges": package/'edges',
        "verify_distance.py": package/'verify_distance.py'}.items()},
}
here = Path(__file__).resolve().parent
(here / "independent-series.json").write_text(json.dumps(out, indent=2) + "\n")
(here / "independent-histogram.json").write_text(json.dumps([
    {"weights": [int(i) for i in w], "distance": int(d), "count": int(c)}
    for (w, d), c in sorted(counts.items())], indent=2) + "\n")
print(json.dumps(out, indent=2))
