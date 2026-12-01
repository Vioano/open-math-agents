"""Check exported support/path certificates, independently of their search code.

Usage: python check_support_dump.py PACKAGE ORIGINAL_STATEMENT DUMP
"""
import ast
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys
import numpy as np

package, statement, dump = map(Path, sys.argv[1:4])
s = statement.read_text().split('def adj :', 1)[1].split('/-- The neighbours of a vertex', 1)[0]
rows = []
for line in s.splitlines()[1:]:
    line = line.strip().rstrip(',')
    if line.startswith('[('):
        rows.append(ast.literal_eval(line[:-1] if line.endswith(']]') else line))
assert len(rows) == 96
adj = [set(tuple(v) for v in row) for row in rows]
fan = json.loads((package/'fan.json').read_text())
rays = [tuple(v['v']) for v in fan['rays']]
costs = [v['l'] for v in fan['rays']]
grad = np.array(json.loads((dump/'gradients.json').read_text()), dtype=np.int64)
pot = np.array(json.loads((dump/'potentials-by-state.json').read_text()), dtype=np.int64)
assert grad.shape == (96, 3) and pot.shape == (96, 96)
assert np.all(pot[0] == 0)
assert np.all(grad @ np.array(rays).T <= costs)
edge_checks = 0
for i, row in enumerate(rows):
    for x, y, z, j in row:
        assert np.all(pot[j] + grad @ np.array([x, y, z]) <= pot[i] + 1)
        edge_checks += 96

tree = {}
for line in (dump/'descent.tsv').read_text().splitlines():
    x, y, z, s, d, u, v, w, t = map(int, line.split())
    key, target = (x, y, z, s), (u, v, w, t)
    assert key not in tree and d > 0
    assert (u-x, v-y, w-z, t) in adj[s]
    tree[key] = d, target
root = (0, 0, 0, 0)
assert root not in tree
for d, target in tree.values():
    assert d - 1 == (0 if target == root else tree[target][0])

anchors = {}
for tri in fan['triangles']:
    for k in product(range(3), repeat=3):
        p = tuple(sum(k[j]*rays[tri[j]][a] for j in range(3)) for a in range(3))
        free = tuple(sorted(tri[j] for j in range(3) if k[j] == 2))
        assert anchors.setdefault(p, free) == free
assert len(anchors) == 1445
tight = {tuple(row[:3]): row[3] for row in json.loads((dump/'tight-facets.json').read_text())}
assert set(tight) == set(anchors)
bound = int(np.max(np.abs(pot))) + 3 * int(np.max(np.abs(grad))) * max(abs(i) for p in anchors for i in p)
assert bound < 2**63
hist = Counter()
for p, free in anchors.items():
    vals = pot + grad @ np.array(p)
    best = np.max(vals, axis=1)
    assert len(tight[p]) == 96
    for label, c in enumerate(tight[p]):
        assert 0 <= c < 96 and vals[label, c] == best[label]
        assert all(int(grad[c] @ np.array(rays[i])) == costs[i] for i in free)
        key = (*p, label)
        d = 0 if key == root else tree[key][0]
        assert d == int(best[label])
        hist[tuple(sorted(costs[i] for i in free)), d] += 1

walks = json.loads((dump/'ray-walks.json').read_text())
assert len(walks) == 50
for ray, cost, walk in zip(rays, costs, walks):
    assert walk[0] == [[0, 0, 0], 0] and walk[-1] == [list(ray), 0]
    assert len(walk)-1 == cost
    for (p, s), (q, t) in zip(walk, walk[1:]):
        assert (*(q[i]-p[i] for i in range(3)), t) in adj[s]

old = {(tuple(row['weights']), row['distance']): row['count'] for row in
       json.loads((Path(__file__).resolve().parent/'independent-histogram.json').read_text())}
assert dict(hist) == old
out = {'edge_inequalities': edge_checks, 'descent_rows': len(tree),
       'all_descent_targets_present_and_decreasing': True,
       'anchors': len(anchors), 'tight_anchor_label_witnesses': len(anchors)*96,
       'translation_walks': len(walks), 'histogram_matches_independent_Bellman_run': True,
       'finite_affine_evaluation_absolute_bound': bound}
(Path(__file__).resolve().parent/'support-dump-check.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps(out, indent=2))
