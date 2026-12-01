"""Cross-check the C++ point verifier against full reverse BFS at totals 4 through 65."""

import argparse
from collections import deque
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess
import tempfile


def all_distances(total):
    states = [
        (a, b, c, total - a - b - c)
        for a in range(total // 4 + 1)
        for b in range(a, (total - a) // 3 + 1)
        for c in range(b, (total - a - b) // 2 + 1)
    ]
    previous = {x: [] for x in states}
    dist = {x: 0 for x in states if x[0] == 0}
    for x in states:
        if x[0] == 0:
            continue
        for i, j in combinations(range(4), 2):
            y = list(x)
            y[j] -= x[i]
            y[i] *= 2
            previous[tuple(sorted(y))].append(x)
    queue = deque(dist)
    while queue:
        x = queue.popleft()
        for parent in previous[x]:
            if parent not in dist:
                dist[parent] = dist[x] + 1
                queue.append(parent)
    return states, dist


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verifier', type=Path)
    args = parser.parse_args()
    rng = Random(41471)
    rows, expected = [], []
    for total in range(4, 66):
        states, dist = all_distances(total)
        for x in states:
            depth = rng.randrange(11)
            shuffled = list(x)
            rng.shuffle(shuffled)
            row = ' '.join(map(str, (total, depth, *shuffled)))
            rows.append(row)
            if x in dist and dist[x] <= depth:
                expected.append(row)
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'cases.tsv'
        source.write_text('\n'.join(rows) + '\n')
        result = subprocess.run([args.verifier.resolve(), source], capture_output=True, text=True)
    # The verifier deliberately prints reachable test cases and returns 1 for the mixed fixture.
    if result.returncode != 1 or result.stdout.splitlines() != expected:
        raise RuntimeError(f'Verifier disagreement or error.\n{result.stderr}')
    print(f'{len(rows)} states agreed, including {len(expected)} reachable within their tested depth.')


if __name__ == '__main__':
    main()
