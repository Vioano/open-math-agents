"""Check the diagonal heart/rectangle correspondence at every generation.

The diagonal translation lemma in proof.md reduces this infinite strip to
the representatives below. Elsewhere the symbolic check in check_local.py
applies. Coordinates (X,Y) here are twice an ordinary face center.
"""
from check_local import CENTER, arcs, orientation, rectangle
from strip import B, Q, F


def upper_heart(x, y, o):
    # Twice the displacement from anchor to the Q heart bounding-box center.
    a, b = ((1, 2), (-2, 1), (-1, -2), (2, -1))[o]
    return 2*x + a < 2*y + b


def occupied(t, n):
    return t is not None and t <= n


def check_center(X, Y):
    heart_clocks = []
    sources = set()
    qcells = set()
    faces = []
    for o, (a, b) in enumerate(CENTER):
        x, y = X - a, Y - b
        if orientation(x, y) != o:
            continue
        f = rectangle(x, y, o)
        faces.append(f)
        if not upper_heart(x, y, o):
            continue
        rim, hollow = arcs(o)
        sides = []
        for offsets in (rim, hollow):
            times = []
            for dx, dy in offsets:
                u, v = sorted((x + dx, y + dy))
                qcells.add((u, v))
                sources.add(F(u, v))
                t = Q(u, v)
                times.append(None if t is None else t-2)
            sides.append(times)
        heart_clocks.append(sides)
    assert len(faces) == 2 and faces[0] == faces[1]
    f = faces[0]
    sources.update(f.perimeter | {f.interior})
    assert all(abs(a-b) < 16 for a, b in sources)
    # These guards also establish the sign required for repeated translations
    # in either infinite tail; all offsets are periodic modulo four.
    if X >= 48:
        assert all(min(a,b) > 0 for a,b in sources | qcells)
    if X <= -49:
        assert all(max(a,b) < -1 for a,b in sources | qcells)
    perimeter = [B(*p) for p in f.perimeter]
    internal = B(*f.interior)
    ticks = perimeter + [internal]
    for rim, hollow in heart_clocks:
        ticks.extend(rim)
        ticks.extend(hollow)
    times = sorted({t for t in ticks if t is not None})
    for n in ([times[0]-1] if times else [0]) + times:
        actual = sum(all(occupied(t,n) for t in rim) and
                     not any(occupied(t,n) for t in hollow)
                     for rim, hollow in heart_clocks)
        wanted = X < Y and all(occupied(t,n) for t in perimeter) and not occupied(internal,n)
        assert actual == int(wanted), (X,Y,n,actual,wanted)


def check():
    count = 0
    for X in range(-80, 80):
        for delta in range(-15, 16, 2):
            check_center(X, X + delta)
            count += 1
    print(f'{count} diagonal face centers, every change of occupancy checked.')


if __name__ == '__main__':
    check()
