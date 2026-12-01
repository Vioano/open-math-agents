"""Walk the faces of the toothpick graph and report enclosed area at specified stages."""

from collections import Counter, defaultdict
from itertools import pairwise
import argparse


DIRECTIONS = (1, 1j, -1, -1j)  # east, north, west, south


def wall_graph(stage):
    walls = defaultdict(set)
    touches = Counter()
    tips = {0j}
    for t in range(1, stage + 1):
        direction = 1j if t % 2 == 1 else 1
        candidates = set()
        for center in tips:
            touches[center] += 1
            for end in (center - direction, center + direction):
                touches[end] += 1
                walls[center].add(end)
                walls[end].add(center)
                candidates.add(end)
        tips = {p for p in candidates if touches[p] == 1}
    return walls


def bounded_areas(stage):
    graph = wall_graph(stage)
    unvisited = {(u, v) for u, adj in graph.items() for v in adj}
    areas = Counter()
    while unvisited:
        u, v = next(iter(unvisited))
        boundary = [u]
        while (u, v) in unvisited:
            unvisited.remove((u, v))
            boundary.append(v)
            reverse = DIRECTIONS.index(u - v)
            # At the head of the directed edge, take the first clockwise
            # available edge from its reverse, keeping the face on the left.
            for i in range(1, 5):
                w = v + DIRECTIONS[(reverse - i) % 4]
                if w in graph[v]:
                    break
            u, v = v, w
        twice_area = sum(int(a.real * b.imag - a.imag * b.real) for a, b in pairwise(boundary))
        if twice_area > 0:
            assert twice_area % 2 == 0
            areas[twice_area // 2] += 1
    return areas


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stages', nargs='*', type=int, default=[30, 31, 32])
    for stage in parser.parse_args().stages:
        if stage < 0 or stage > 1024:
            parser.error('choose a stage from 0 through 1024')
        counts = bounded_areas(stage)
        area = sum(size * number for size, number in counts.items())
        print(f'Stage {stage}: area {area}; faces by area {dict(sorted(counts.items()))}')
