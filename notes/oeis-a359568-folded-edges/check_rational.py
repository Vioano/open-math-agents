"""Replay the proposed folds on the square, keeping rational polygonal layers.

The count records distinct straight supporting lines of positive-length creases.
Shared polygon boundaries and isolated contacts never create an extra crease.
"""

from fractions import Fraction as Q
from itertools import pairwise
import sys


def support(segment):
    (x1, y1), (x2, y2) = segment
    a, b = y2 - y1, x1 - x2
    scale = a or b
    return a / scale, b / scale, (a * x1 + b * y1) / scale


def merge_segments(segments):
    groups = {}
    for p, q in segments:
        if p != q:
            groups.setdefault(support((p, q)), []).append(tuple(sorted((p, q))))
    merged = []
    for intervals in groups.values():
        intervals.sort()
        start, end = intervals[0]
        for p, q in intervals[1:]:
            if p <= end:
                end = max(end, q)
            else:
                merged.append((start, end))
                start, end = p, q
        merged.append((start, end))
    return merged


class Fold:
    """Keep the half-plane a*x + b*y >= c and reflect its complement."""

    def __init__(self, a, b, c):
        self.a, self.b, self.c = Q(a), Q(b), Q(c)
        self.norm_squared = self.a**2 + self.b**2

    def side(self, p):
        return self.a * p[0] + self.b * p[1] - self.c

    def reflect(self, p):
        t = 2 * self.side(p) / self.norm_squared
        return p[0] - t * self.a, p[1] - t * self.b

    def intersection(self, p, q):
        t = self.side(p) / (self.side(p) - self.side(q))
        return tuple(x + t * (y - x) for x, y in zip(p, q))

    def clip_polygon(self, polygon, sign):
        vertices = []
        for p, q in pairwise(polygon + [polygon[0]]):
            s, t = sign * self.side(p), sign * self.side(q)
            if s >= 0:
                vertices.append(p)
            if s * t < 0:
                vertices.append(self.intersection(p, q))
        return vertices

    def apply(self, layers, creases):
        next_layers, next_creases = [], []
        for polygon in layers:
            signs = [self.side(p) for p in polygon]
            if min(signs) >= 0:
                next_layers.append(polygon)
            elif max(signs) <= 0:
                next_layers.append([self.reflect(p) for p in polygon])
            else:
                kept = self.clip_polygon(polygon, 1)
                moved = self.clip_polygon(polygon, -1)
                next_layers.extend([kept, [self.reflect(p) for p in moved]])
                on_axis = [p for p in kept if self.side(p) == 0]
                # Both signs occurred in this two-dimensional layer.
                assert len(set(on_axis)) >= 2
                next_creases.append((min(on_axis), max(on_axis)))
        for p, q in creases:
            s, t = self.side(p), self.side(q)
            if min(s, t) >= 0:
                next_creases.append((p, q))
            elif max(s, t) <= 0:
                next_creases.append((self.reflect(p), self.reflect(q)))
            else:
                z = self.intersection(p, q)
                next_creases.extend([(p if s > 0 else self.reflect(p), z),
                                     (q if t > 0 else self.reflect(q), z)])
        return next_layers, merge_segments(next_creases)


def check(n):
    half = Q(1, 2)
    layers = [[(-half, -half), (half, -half), (half, half), (-half, half)]]
    creases = []
    folds = [Fold(1, 0, 0), Fold(-1, 1, 0)]
    folds.extend(Fold(1, -2, -Q(1, 2 * 3**j)) for j in range(1, n - 1))
    print("folds  positive-area layers  distinct crease lines")
    print("0      1                     0")
    for stage, fold in enumerate(folds[:n], 1):
        layers, creases = fold.apply(layers, creases)
        count = len({support(segment) for segment in creases})
        expected = 1 if stage == 1 else 3 * 2**(stage - 2) + stage - 2
        if count != expected:
            raise ValueError(f"Stage {stage}: expected {expected} crease lines, got {count}")
        print(f"{stage:<7}{len(layers):<22}{count}")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
