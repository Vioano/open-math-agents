# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint==0.8.0"]
# ///
"""Run with uv run --script verify.py. All numerical tests use Arb balls."""
from flint import acb, arb, ctx

ctx.prec = 100
k = 13_999_527

# Compute the indexed zero independently from the published decimal table.
t = acb.zeta_zero(k).imag
pi = arb.pi()
e = arb(1).exp()
x = t / (2 * pi)
delta = x * (x.log() - 1) + arb(7) / 8 - k
w = ((k - arb(7) / 8) / e).lambertw()
gap = t - 2 * pi * e * w.exp()

assert delta > arb("1.00413") and delta < arb("1.00414")
assert gap > arb("0.45397") and gap < arb("0.45399")
print(f"k = {k}")
print(f"zero ordinate = {t}")
print(f"smooth count minus k = {delta}")
print(f"floor(smooth count) - k + 1 = {int(delta.floor().fmpz())+1}")
print(f"ordinate minus Lambert W threshold = {gap}")
