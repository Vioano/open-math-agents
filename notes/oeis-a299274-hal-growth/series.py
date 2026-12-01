# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Reduce a verified histogram to P(x)/Q(x), normalized at x=0."""
import json
import sys
from collections import defaultdict
from pathlib import Path

import sympy as sp


def coefficients(poly):
    return [int(poly.nth(i)) for i in range(poly.degree()+1)]


def main(histogram):
    x = sp.Symbol("x")
    terms = defaultdict(dict)
    for row in Path(histogram).read_text().splitlines():
        a, b, c, distance, multiplicity = map(int, row.split())
        weights = tuple(w for w in (a, b, c) if w)
        terms[weights][distance] = multiplicity
    fractions = []
    denominator = sp.Poly(1, x, domain=sp.ZZ)
    for weights, counts in terms.items():
        divisor = sp.Poly(sp.prod(1-x**cost for cost in weights), x, domain=sp.ZZ)
        numerator = sp.Poly.from_dict({(i,): n for i, n in counts.items()}, x, domain=sp.ZZ)
        fractions.append((numerator, divisor))
        denominator = sp.lcm(denominator, divisor)
    numerator = sum((n*denominator.exquo(d) for n, d in fractions),
                    sp.Poly(0, x, domain=sp.ZZ))
    common = sp.gcd(numerator, denominator)
    numerator, denominator = numerator.exquo(common), denominator.exquo(common)
    if denominator.nth(0) < 0:
        numerator, denominator = -numerator, -denominator
    print(json.dumps({"numerator": coefficients(numerator),
                      "denominator": coefficients(denominator)}, indent=2))


if __name__ == "__main__":
    main(sys.argv[1])
