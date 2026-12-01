"""Replay the explicit square placements from independent.cpp on unit cells."""
import sys
from pathlib import Path


def verify(line):
    width, target, nodes, *placements = line.split()
    width, target = int(width), int(target)
    occupied = set()
    sizes = set()
    highest = 0
    for token in placements:
        x, y, side = map(int, token.split(","))
        if not (1 <= side <= width and side not in sizes and 0 <= x <= width - side and y >= 0):
            raise ValueError(f"Invalid square {token}")
        if y > 0 and any((c, y - 1) not in occupied for c in range(x, x + side)):
            raise ValueError(f"Unsupported square {token}")
        cells = {(c, r) for c in range(x, x + side) for r in range(y, y + side)}
        if cells & occupied:
            raise ValueError(f"Overlap at square {token}")
        occupied.update(cells)
        sizes.add(side)
        highest = max(highest, y + side)
    full = next(y for y in range(highest + 1) if any((x, y) not in occupied for x in range(width)))
    if full != target:
        raise ValueError(f"Advertised height {target}, verified {full}")
    print(f"width {width}, height {full}, {len(sizes)} distinct squares, {len(occupied)} occupied cells, {nodes} search calls")


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("independent-witnesses.txt")
    for entry in source.read_text().splitlines():
        verify(entry)
