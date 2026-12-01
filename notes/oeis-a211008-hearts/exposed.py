"""Equivalence of the two-port update and growth at a physically exposed tip."""
from math import inf
from check_local import orientation, endpoint_pairs, rotate
from strip import F, Q


def translate(x, y, d):
    return (x+d[0],y+d[1])


def check():
    # At each endpoint, these two parents, the candidate and its sibling
    # are all four possible parity-compatible incident quarter circles.
    for x in range(4):
        for y in range(4):
            o = orientation(x,y)
            for (a,b), sibling in zip(endpoint_pairs(o), rotate(((0,1),(1,0)),o)):
                at = lambda d: F(*translate(x,y,d))
                assert at(a) == at(b) or at(sibling) == F(x,y)
    for x in range(-48,48):
        for d in range(5):
            y = x+d
            o = orientation(x,y)
            at = lambda v: Q(*translate(x,y,v)) or inf
            for (a,b), sibling in zip(endpoint_pairs(o), rotate(((0,1),(1,0)),o)):
                early, late = sorted((at(a),at(b)))
                # A discrepancy would require an absent candidate, an
                # occupied sibling, and exactly one of the two parents.
                assert max(early,at(sibling)) >= min(late,at((0,0)))
    print('16 interior classes and both physical endpoints at all 480 seam representatives verified.')


if __name__ == '__main__':
    check()
