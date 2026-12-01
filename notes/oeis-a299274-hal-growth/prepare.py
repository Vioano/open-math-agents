"""Prepare exact integer ray and cone data for the finite Bellman check."""
from fractions import Fraction
from pathlib import Path
import json
import sys


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    return (
        x[1]*y[2] - x[2]*y[1],
        x[2]*y[0] - x[0]*y[2],
        x[0]*y[1] - x[1]*y[0],
    )


def prepare(destination):
    directory = Path(__file__).resolve().parent
    fan = json.loads((directory / "fan.json").read_text())
    shifts = [tuple(map(int, line.split()[2:])) for line in
              (directory / "edges").read_text().splitlines()]
    rays = fan["rays"]
    bounds = [Fraction(0)] * len(rays)
    cones = []
    for ids in fan["triangles"]:
        v = [rays[i]["v"] for i in ids]
        rows = [cross(v[(j+1) % 3], v[(j+2) % 3]) for j in range(3)]
        determinant = dot(rows[0], v[0])
        assert determinant > 0
        for index, row in zip(ids, rows):
            bounds[index] = max(bounds[index],
                                *(Fraction(abs(dot(row, shift)), determinant)
                                  for shift in shifts))
        cones.append((determinant, ids, rows))
    with Path(destination).open("w") as output:
        print(len(rays), len(cones), file=output)
        for ray, bound in zip(rays, bounds):
            ceiling = -(-bound.numerator // bound.denominator)
            print(*ray["v"], ray["l"], ceiling, file=output)
        for determinant, ids, rows in cones:
            print(determinant, *ids, *(v for row in rows for v in row), file=output)


if __name__ == "__main__":
    prepare(sys.argv[1])
