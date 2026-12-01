"""Birth clocks used in the proof of the two-toothpick correspondence.

None denotes a cell or ordinary toothpick that is never born.
"""
from functools import lru_cache
from check_local import ordinary_center as F


def delay(t, offset):
    return None if t is None else t + offset


@lru_cache(maxsize=None)
def B(x, y):
    """Ordinary center birth. The quarter-window recursion is cited in proof.md."""
    x, y = abs(x), abs(y)
    shift = 0
    while x and y:
        side = 1 << (max(x.bit_length(), (y - 1).bit_length()) - 1)
        if x < side and y <= side:
            raise AssertionError("not the smallest enclosing dyadic window")
        if y >= side:
            x, y = abs(x - side), y - side
            shift += 2 * side
        else:
            x, y = side - y, x - side + 1
            shift += 2 * side - 1
    if x == 0 and y <= 1:
        return shift + 1 + y
    return None


def Q(x, y):
    """Candidate for the Q birth clock; dynamics.py proves its defining rule."""
    if x > y:
        return Q(y, x)
    if x == y:
        if x == 0:
            return 1
        if x % 2 == 0:
            return None
        return 2 - x if x < 0 else x + 4
    if y - x <= 2 and x >= -1 and x % 4 == 3:
        return 2 if x == -1 else x + 7
    return delay(B(*F(x, y)), 2)
