"""Reconstruct all TSC edges from the IZA CIF in the primitive coordinates of PR #140808.

Run: python3 verify_cif.py /path/to/TSC.cif /path/to/oeis-a033616.lean
The network compared against the CIF is the adjacent file named edges.
The computation uses integer coordinates in units of one ten-thousandth
of the cubic cell. Floating point is used only to display distances.
"""

from collections import Counter
from decimal import Decimal
from fractions import Fraction
from math import sqrt
from pathlib import Path
import re
import sys

PERIOD = 10000


def coordinate(text):
    scaled = Decimal(text) * PERIOD
    assert scaled == int(scaled)
    return int(scaled)


def symmetry_image(point, operation):
    result = []
    for expression in operation.split(","):
        match = re.fullmatch(r"(1/2)?([+-])([xyz])", expression)
        assert match, expression
        shift = PERIOD // 2 if match[1] else 0
        value = point["xyz".index(match[3])]
        result.append((shift + (value if match[2] == "+" else -value)) % PERIOD)
    return tuple(result)


def primitive_shift(delta):
    x, y, z = delta
    coords = (y + z - x, x + z - y, x + y - z)
    assert all(value % PERIOD == 0 for value in coords)
    return tuple(value // PERIOD for value in coords)


def undirected_edge(i, j, shift):
    return min((i, j, *shift), (j, i, *(-v for v in shift)))


def verify(cif_file, statement_file):
    cif = cif_file.read_text()
    assert re.search(r"_symmetry_Int_Tables_number\s+225\b", cif)
    cells = [Fraction(re.search(r"_cell_length_" + axis + r"\s+([0-9.]+)", cif)[1])
             for axis in "abc"]
    angles = [Fraction(re.search(r"_cell_angle_" + alpha + r"\s+([0-9.]+)", cif)[1])
              for alpha in ("alpha", "beta", "gamma")]
    assert cells == [Fraction(30742, 1000)] * 3 and angles == [90] * 3
    operations = re.findall(r"^'([^'\n]+,[^'\n]+,[^'\n]+)'$", cif, re.M)
    assert len(set(operations)) == 192
    atoms = {}
    for site, x, y, z in re.findall(
            r"^\s*([TO][0-9]+)\s+(?:Si|O)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s*$",
            cif, re.M):
        point = tuple(map(coordinate, (x, y, z)))
        atoms[site] = {symmetry_image(point, op) for op in operations}
    assert set(atoms) == {"T1", "T2", *(f"O{i}" for i in range(1, 8))}
    oxygens = set().union(*(atoms[f"O{i}"] for i in range(1, 8)))
    assert [len(atoms[t]) for t in ("T1", "T2")] == [192, 192] and len(oxygens) == 768

    # The proposed statement supplies an explicit coordinate map for its labels.
    labels = {}
    cubic_copies = {}
    centering = [(0, 0, 0), (0, 5000, 5000), (5000, 0, 5000), (5000, 5000, 0)]
    for index, site, x, y, z in re.findall(
            r"i = (\d+): (T[12]) at \(([\d.]+), ([\d.]+), ([\d.]+)\)",
            statement_file.read_text()):
        number = int(index) + 1
        point = tuple(map(coordinate, (x, y, z)))
        assert number not in labels
        labels[number] = (point, site)
        for shift in centering:
            cell_point = tuple((v + w) % PERIOD for v, w in zip(point, shift))
            assert cell_point in atoms[site] and cell_point not in cubic_copies
            cubic_copies[cell_point] = number
    assert set(labels) == set(range(1, 97)) and labels[1][1] == "T1"
    assert set(cubic_copies) == atoms["T1"] | atoms["T2"]

    # The two oxygen bonds are separated from every other T site by a distance gap.
    # The half-open minimum-image interval contains the closest image in each axis.
    edges = Counter()
    largest_second = 0
    smallest_third = 3 * PERIOD ** 2
    for oxygen in oxygens:
        near = []
        for point, number in cubic_copies.items():
            diff = tuple((t - o + PERIOD // 2) % PERIOD - PERIOD // 2
                         for t, o in zip(point, oxygen))
            square = sum(d * d for d in diff)
            actual = tuple(o + d for o, d in zip(oxygen, diff))
            near.append((square, number, actual))
        near.sort()
        largest_second = max(largest_second, near[1][0])
        smallest_third = min(smallest_third, near[2][0])
        ends = []
        for _, number, position in near[:2]:
            label_point, _ = labels[number]
            shift = primitive_shift(tuple(a - b for a, b in zip(position, label_point)))
            ends.append((number, shift))
        (i, a), (j, b) = ends
        edges[undirected_edge(i, j, tuple(t - s for s, t in zip(a, b)))] += 1
    aa = cells[0] ** 2 / PERIOD ** 2
    assert largest_second * aa < Fraction(17, 10) ** 2
    assert smallest_third * aa > Fraction(24, 10) ** 2
    # Other periodic images of the same cubic T atom are at least half a cell away.
    assert cells[0] / 2 > Fraction(24, 10)
    assert len(edges) == 192 and set(edges.values()) == {4}
    listed = [tuple(map(int, row.split())) for row in Path(__file__).with_name("edges").read_text().splitlines()]
    assert len(listed) == 192
    assert {undirected_edge(i, j, d) for i, j, *d in listed} == set(edges)
    print("384 T and 768 O per cubic cell; 96 primitive T labels and 192 edge orbits match")
    print("root label 1 belongs to T1; four bridges per edge orbit in the cubic cell")
    print(f"largest bonded separation {sqrt(largest_second * aa):.5f} Å")
    print(f"smallest separation to any third T site {sqrt(smallest_third * aa):.5f} Å")


if __name__ == "__main__":
    verify(Path(sys.argv[1]), Path(sys.argv[2]))
