# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Compare the certificate with Sloane's printed polynomials in an OEIS .seq file.

Usage: uv run --script compare_source.py /path/to/A299274.seq
Source: https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A299/A299274.seq
"""
import ast
import json
import sys
from pathlib import Path

import sympy as sp

x = sp.Symbol("x")


def polynomial(node):
    if isinstance(node, ast.Name) and node.id == "x":
        return x
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return sp.Integer(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -polynomial(node.operand)
    if isinstance(node, ast.BinOp):
        left, right = polynomial(node.left), polynomial(node.right)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Pow) and right.is_Integer and right >= 0:
            return left**right
    raise ValueError(f"unexpected expression in OEIS polynomial: {ast.dump(node)}")


def read_source(lines):
    fields = [line.removeprefix("%F A299274 ").strip() for line in lines
              if line.startswith("%F A299274 ")]
    split = fields.index("and")
    p, q = fields[split-1], fields[split+1]
    return [polynomial(ast.parse(t.rstrip(".").replace("^", "**"), mode="eval").body)
            for t in (p, q)]


if __name__ == "__main__":
    p, q = read_source(Path(sys.argv[1]).read_text().splitlines())
    result = json.loads(Path(__file__).with_name("result.json").read_text())
    numerator, denominator = [sum(c*x**i for i, c in enumerate(result[key]))
                              for key in ("numerator", "denominator")]
    difference = sp.Poly(numerator*q-p*denominator, x, domain=sp.ZZ)
    if not difference.is_zero or q.subs(x, 0) != 1 or denominator.subs(x, 0) != 1:
        raise SystemExit("The source and computed fractions differ.")
    print(f"OEIS degrees {sp.degree(p, x)}/{sp.degree(q, x)}, Q(0)=1, P*q-p*Q = 0")
