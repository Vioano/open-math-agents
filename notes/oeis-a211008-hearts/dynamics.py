"""Check the infinite Q-toothpick clock from the ordinary toothpick clock.

Run `python3 dynamics.py` in this directory. The finite boundary check uses
the ordinary-clock strip translation lemma in the accompanying proof. The
interior check uses only congruence classes and the two original incidence
rules. No simulated generations or sampled Q data are inputs.
"""

from strip import B, F, Q


# Johnston's two incident pairs at a candidate cell, in the order nh, nv.
# Each triple gives the parent's relative x and y and its required orientation.
PORTS = (
    (((-1, 1, 2), (-1, 0, 1)), ((0, -1, 3), (1, -1, 2))),
    (((1, 1, 3), (1, 0, 0)), ((-1, -1, 3), (0, -1, 2))),
    (((1, 0, 3), (1, -1, 0)), ((-1, 1, 0), (0, 1, 1))),
    (((-1, 0, 2), (-1, -1, 1)), ((0, 1, 0), (1, 1, 1))),
)


def orientation(x, y):
    return (x % 2) ^ (3 * (y % 2))


def verify_orientations():
    """All parents of a wrong candidate orientation are themselves wrong."""
    for x in range(2):
        for y in range(2):
            for candidate, ports in enumerate(PORTS):
                correct = candidate == orientation(x, y)
                for pair in ports:
                    for dx, dy, expected in pair:
                        assert (orientation(x + dx, y + dy) == expected) == correct
    # Reflection exchanges the two ports and fixes the dynamics.
    for o, ports in enumerate(PORTS):
        reflected = {frozenset((dy, dx, -t % 4) for dx, dy, t in pair)
                     for pair in ports}
        assert reflected == {frozenset(pair) for pair in PORTS[-o % 4]}


def plus(clock, delay):
    return None if clock is None else clock + delay


def trigger(first, second):
    """First update at which exactly one endpoint parent was already present."""
    if first == second:
        return None
    if first is None:
        return second + 1
    if second is None:
        return first + 1
    return min(first, second) + 1


def scheduled(x, y):
    ports = PORTS[orientation(x, y)]
    times = [trigger(*(Q(x + dx, y + dy) for dx, dy, _ in pair))
             for pair in ports]
    return min((t for t in times if t is not None), default=None)


def verify_interior():
    # F(x+4a,y+4b)=F(x,y)+(2a,2b) by its definition. One pair
    # collapses to one clock, the other gives the ordinary parents of F(x,y).
    for x in range(4):
        for y in range(4):
            u, v = F(x, y)
            if (u + v) % 2 == 0:
                ordinary = {(u - 1, v), (u + 1, v)}
            else:
                ordinary = {(u, v - 1), (u, v + 1)}
            mapped = [{F(x + dx, y + dy) for dx, dy, _ in pair}
                      for pair in PORTS[orientation(x, y)]]
            assert ordinary in mapped and sorted(map(len, mapped)) == [1, 2]
    # F displacements are at most two in either coordinate. These bounds
    # contain every preimage of the ordinary seed, which has no parents.
    offsets = [(F(x, y)[0] - x // 2, F(x, y)[1] - y // 2)
               for x in range(4) for y in range(4)]
    assert all(abs(a) <= 2 and abs(b) <= 2 for a, b in offsets)
    seeds = {(x, y) for x in range(-4, 6) for y in range(-4, 6)
             if F(x, y) == (0, 0)}
    assert seeds == {(-2, -1), (-2, 2), (-1, -1), (-1, 2)}
    assert all(y - x <= 4 for x, y in seeds)


def verify_boundary():
    # Every parent of a point in 0<=y-x<=4 lies in |y-x|<=6.
    # In both tails a simultaneous outward translation by 32 preserves
    # all F offset cases, adds 32 to every finite ordinary birth time,
    # and preserves absence. The Q correction clocks have the same law.
    # The ordinary strip lemma applies since each image is at distance <16
    # from the diagonal, including parents in the reflected half.
    for d in range(-6, 7):
        for x in range(4):
            u, v = F(min(x, x+d), max(x, x+d))
            assert abs(v-u) < 16
    for x in range(-48, 48):
        for d in range(5):
            y = x + d
            if (x, y) == (0, 0):
                assert Q(x, y) == 1
            else:
                assert Q(x, y) != 1
                assert Q(x, y) == scheduled(x, y), (x, y, Q(x, y), scheduled(x, y))


if __name__ == '__main__':
    verify_orientations()
    verify_interior()
    verify_boundary()
    print('4 orientation classes, 16 interior projection classes, '
          '4 ordinary-seed preimages and 480 boundary equations verified.')
