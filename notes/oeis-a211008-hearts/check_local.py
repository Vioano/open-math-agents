"""Exact local template checks for the Q-toothpick/rectangle conjecture.

A Q anchor is the integer cell used by Nathaniel Johnston's count_shapes.c.
Ordinary centers use the stage-one vertical toothpick of length two at (0,0).
Python // and % give floor division and nonnegative residues, including at
negative coordinates. The checks involve no fixed automaton time or radius.
"""
from collections import defaultdict
from itertools import product
from typing import NamedTuple


# Offsets from (floor(x/2),floor(y/2)), indexed by (x mod 4, y mod 4).
SHIFT = (
    ((1, -1), (1, 1), (0, 0), (0, 0)),
    ((1, -1), (1, 1), (2, 0), (2, 0)),
    ((0, 0), (0, 0), (1, -1), (1, 1)),
    ((2, 0), (2, 0), (1, -1), (1, 1)),
)
# Offset from the Q anchor to twice the ordinary rectangle center.
CENTER = ((2, 1), (0, 0), (1, -2), (3, -1))


def ordinary_center(x, y):
    """The ordinary site F(x,y) in the upper-sector chart, even on its extension."""
    dx, dy = SHIFT[x % 4][y % 4]
    return x // 2 + dx, y // 2 + dy


def orientation(x, y):
    return 3 - (x % 2) if y % 2 else x % 2


def rotate(points, o):
    """Transform orientation 0 coordinates to those of Johnston orientation o."""
    for _ in range((-o) % 4):
        points = tuple((y, -x) for x, y in points)
    return tuple(points)


def arcs(o):
    """Pair of tuples (occupied offsets, empty offsets), relative to a Q anchor."""
    rim = ((0, 0), (-1, 1), (-1, 2), (0, 2), (1, 2), (2, 2), (2, 1), (1, 0))
    return rotate(rim, o), rotate(((0, 1), (1, 1)), o)


def endpoint_pairs(o):
    """Two pairs of relative cells tested for exactly one occupied source."""
    return rotate(((-1, 1), (-1, 0)), o), rotate(((0, -1), (1, -1)), o)


def parents(p):
    x, y = p
    dx, dy = (0, 1) if (x + y) % 2 else (1, 0)
    return frozenset(((x + dx, y + dy), (x - dx, y - dy)))


def edge_center(a, b):
    """Unique ordinary toothpick that can supply this unit edge."""
    x, y = a
    u, v = b
    assert abs(x - u) + abs(y - v) == 1
    return a if (x + y) % 2 == (y == v) else b


class Rectangle(NamedTuple):
    lower_left: tuple[int, int]
    width: int
    height: int
    perimeter: frozenset[tuple[int, int]]
    interior: tuple[int, int]


def rectangle(x, y, o):
    """Ordinary upper-sector rectangle for a Q anchor and its actual orientation.

    lower_left and lengths use the ordinary grid. perimeter is the set of
    ordinary centers that must occur, and interior is the one that must not.
    The function also accepts the wrong-side candidate, which check proves
    inconsistent. Sector determination or reflection is the caller's job.
    """
    assert o == orientation(x, y)
    dx, dy = CENTER[o]
    w, h = (2, 1) if o % 2 == 0 else (1, 2)
    a, b = (x + dx - w) // 2, (y + dy - h) // 2
    assert (2 * a + w, 2 * b + h) == (x + dx, y + dy)
    edges = {edge_center((a + i, b + j), (a + i + 1, b + j))
             for i in range(w) for j in (0, h)}
    edges.update(edge_center((a + i, b + j), (a + i, b + j + 1))
                 for j in range(h) for i in (0, w))
    middle = (edge_center((a, b + 1), (a + 1, b + 1)) if h == 2
              else edge_center((a + 1, b), (a + 1, b + 1)))
    return Rectangle((a, b), w, h, frozenset(edges), middle)


def check():
    candidates = defaultdict(list)
    for x, y in product(range(4), repeat=2):
        o = orientation(x, y)

        def images(offsets):
            return frozenset(ordinary_center(x + a, y + b) for a, b in offsets)

        # The XOR on the duplicated parent vanishes; the other is precisely
        # the ordinary toothpick test. Compare sets after recording arity 2.
        qparents = [images(offsets) for offsets in endpoint_pairs(o)]
        assert sorted(map(len, qparents)) == [1, 2]
        assert parents(ordinary_center(x, y)) in qparents
        face = rectangle(x, y, o)
        present, absent = map(images, arcs(o))
        assert len(face.perimeter) == 5 and face.perimeter <= present
        good = present.isdisjoint(absent)
        dx, dy = CENTER[o]
        candidates[(x + dx) % 4, (y + dy) % 4].append(good)
        if good:
            extra, = present - face.perimeter
            assert absent == {face.interior}
            middle = tuple((a + b) // 2 for a, b in zip(extra, face.interior))
            assert middle in face.perimeter
            assert parents(middle) == {extra, face.interior}
        print(f'Q anchor {(x, y)} orientation {o}:', 'admissible' if good else 'inconsistent')
    assert len(candidates) == 8
    assert all(sorted(options) == [False, True] for options in candidates.values())
    print('All 16 local transition and heart tests passed; one admissible anchor per ordinary rectangle.')


if __name__ == '__main__':
    check()
