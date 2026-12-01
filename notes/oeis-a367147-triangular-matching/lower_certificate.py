"""Verify the 31-to-30 Hall obstruction using only integer arithmetic."""
from itertools import product

# One red point in each orbit of a 120-degree rotation, including the fixed origin.
REPRESENTATIVES = (
    (0, 0), (-5, 0), (-4, 0), (-4, 1), (-3, -1), (-3, 1),
    (-2, -1), (-2, 0), (-2, 1), (-1, -1), (-1, 1),
)


def rotation(p):
    m, n = p
    return -m-n, m


def sign_surd(a, b):
    """Sign of a + b*sqrt(3). Squaring is used only for opposite signs."""
    if b < 0:
        return -sign_surd(-a, -b)
    if b == 0:
        return (a > 0) - (a < 0)
    if a >= 0:
        return 1
    return (3*b*b > a*a) - (3*b*b < a*a)


def distance_comparison(red, blue):
    """Compare squared distance with (88-50*sqrt(3))/3."""
    m, n = red
    a, b = blue
    # Six times red - blue is (u-v*sqrt(3), w*sqrt(3)-z).
    u, v, w, z = 6*m+3*n, 3*a+2, 3*n, 3*a+6*b
    return sign_surd(u*u+3*v*v+3*w*w+z*z-1056, 600-2*u*v-2*w*z)


def check():
    red = {p for r in REPRESENTATIVES for p in (r, rotation(r), rotation(rotation(r)))}
    assert len(red) == 31 and all(max(abs(m), abs(n)) <= 5 for m, n in red)

    # A red point has |x| <= 7.5, |y| < 5. When |a| >= 21 the blue x
    # coordinate has absolute value > 14. When |a| <= 20 and |b| >= 21
    # its y coordinate has absolute value >= 11. The tested radius is < 1.
    assert sign_surd(88, -50) > 0 and sign_surd(85, -50) < 0
    neighbors, on_boundary = [], []
    for blue in product(range(-20, 21), repeat=2):
        sign = min(distance_comparison(r, blue) for r in red)
        if sign < 0:
            neighbors.append(blue)
        elif sign == 0:
            on_boundary.append(blue)
    assert len(neighbors) == 30 and len(on_boundary) == 6
    print('31 red vertices, 30 blue neighbors at strict radius, 6 more at equality.')


if __name__ == '__main__':
    check()
