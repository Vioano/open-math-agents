# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint==0.8.0"]
# ///
"""Recompute the indexed zero and both sides of OEIS A282794, Conjecture 3."""
from flint import acb, arb, ctx

ctx.prec = 100
k = 30_930_930
t = acb.zeta_zero(k).imag
pi = arb.pi()
e = arb(1).exp()
x = t / (2 * pi)
delta = x * (x.log() - 1) + arb(7) / 8 - k
w = ((k - arb(15) / 8) / e).lambertw()
gap = t - 2 * pi * e * w.exp()

assert arb("-2.05063") < delta < arb("-2.05062")
assert arb("-0.45108") < gap < arb("-0.45107")
value = int(delta.floor().fmpz()) + 1
assert value == -2
print(f"k = {k}")
print(f"zero ordinate = {t}")
print(f"smooth count minus k = {delta}")
print(f"floor(smooth count) - k + 1 = {value}")
print(f"ordinate minus Lambert W threshold = {gap}")
