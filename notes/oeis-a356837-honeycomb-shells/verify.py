"""Verify Wu's recurrence from the published {3,5,3} tree, using integers."""
import argparse
import hashlib
import re
import zipfile
from pathlib import Path

ARCHIVE_SHA256 = "1f5d641837c6f2924afaf7d112326f02f4e6df1523d69eabfd3f8ed83fa8aa4d"
Q = [1, -13, 11, -29, 29, -11, 13, -1]
P = [1, 7, 11, 23, 23, 11, 7, 1]


def require(test, message):
    if not test:
        raise ValueError(message)


def read_tree(archive):
    require(hashlib.sha256(archive.read_bytes()).hexdigest() == ARCHIVE_SHA256,
            "Archive SHA-256 mismatch")
    with zipfile.ZipFile(archive) as z:
        dump = z.read("honeycombs/dumps/353h.txt").decode("ascii")
    header, states = dump.split("\nstates ", 1)
    require("celltypes 1\ncelltype 0 20\n" in header, "Unexpected geometry")
    count, root, *states = states.splitlines()
    require((count, root) == ("569", "568") and len(states) == 569,
            "Unexpected state header")
    children = []
    for expected, line in enumerate(states):
        tag, index, degree, moves = line.split(maxsplit=3)
        require((tag, index, degree) == ("state", str(expected), "20"),
                f"Unexpected state header at {expected}")
        # A parenthesized face list encodes one side connection (paper §2).
        ports = re.sub(r"\( (?:[0-9]+ )+\)", "S", moves).split()
        require(len(ports) == 20 and ports.count("P") == (expected != int(root))
                and all(p in ("P", "S") or (p.isdecimal() and int(p) < 569)
                        for p in ports), f"Malformed ports at state {expected}")
        children.append([int(port) for port in ports if port.isdecimal()])
    return int(root), children


def verify(archive):
    root, children = read_tree(archive)
    layer = [0] * len(children)
    layer[root] = 1
    layers = [layer]
    for _ in range(9):
        successor = [0] * len(layer)
        for parent, multiplicity in enumerate(layer):
            for child in children[parent]:
                successor[child] += multiplicity
        layer = successor
        layers.append(layer)
    totals = [sum(layer) for layer in layers]
    coefficient = lambda i: sum(q * totals[i-j] for j, q in enumerate(Q) if j <= i)
    require([coefficient(i) for i in range(8)] == P, "Wrong numerator")
    require(coefficient(8) == 0, "Layer 8 residual is nonzero")
    residual = [sum(q * layers[9-j][s] for j, q in enumerate(Q)) for s in range(569)]
    require(residual == [0] * 569, "Layer 9 vector recurrence failed")
    print("states:", len(children), "root:", root, "child ports:", sum(map(len, children)))
    print("shells 0..9:", totals)
    print("Q(x) S(x), coefficients 0..7:", P)
    print("degree 8 residual:", coefficient(8), "degree 9 zero state residuals:", residual.count(0))
    print("The vector recurrence propagates in every subsequent layer by linearity.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Figshare honeycombs.zip")
    verify(parser.parse_args().archive)
