#!/usr/bin/env python3
"""Check the two A247308 formulas against the 2022 Figshare GRTS using integers."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile


def multiply(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return product


def load_rules(archive):
    with ZipFile(archive) as source:
        data = source.read("honeycombs/dumps/435h.txt")
    digest = hashlib.sha256(data).hexdigest()
    assert digest == "b60c9ca3f6e11024951a3814d0557d5579dd538717765198929bd4d976bbbc83"
    lines = data.decode().splitlines()
    header, = [i for i, line in enumerate(lines) if line.startswith("states ")]
    count = int(lines[header].split()[1])
    roots = list(map(int, lines[header + 1].split()))
    assert count == 3175 and len(set(roots)) == len(roots) == 5
    rules = [None] * count
    token_pattern = r"\(\s*(?:\d+\s*)+\)|P|\d+"
    for line in lines[header + 2:]:
        if not line.strip():
            continue
        state, sid, arity, ports = line.split(maxsplit=3)
        sid = int(sid)
        tokens = re.findall(token_pattern, ports)
        assert not re.sub(token_pattern, "", ports).strip()
        assert state == "state" and 0 <= sid < count and rules[sid] is None
        assert int(arity) == len(tokens) == 6 and tokens.count("P") == int(sid not in roots)
        children = []
        for token in tokens:
            if token.isdecimal():
                child = int(token)
                assert 0 <= child < count
                children.append(child)
            elif token != "P":
                assert all(0 <= int(port) < 6 for port in re.findall(r"\d+", token))
        rules[sid] = children
    assert all(row is not None for row in rules)
    return rules, roots, digest


def check(archive):
    rules, roots, digest = load_rules(archive)
    size = len(rules)
    # Q = 1 minus the OEIS 2020 right-hand-side coefficients in backwards order.
    Q = [1, -3, -2, -7, -1, 5, -3, 2, 18, -18, -2, 3, -5, 1, 7, 2, 3, -1]
    F = [1, -2, -4, -11, -12, -7, -10, -8, 10, -8, -10, -7, -12, -11, -4, -2, 1]
    P = multiply([1, 1], [1, 2, 8, 9, 8, 17, 10, 0, 10, 0, 10, 17, 8, 9, 8, 2, 1])
    assert Q == multiply([1, -1], F)

    # Aggregate forward row vectors: addresses count ports with multiplicity.
    start = [int(i in roots) for i in range(size)]
    rows = [start]
    for _ in range(18):
        new = [0] * size
        for sid, multiplicity in enumerate(rows[-1]):
            for child in rules[sid]:
                new[child] += multiplicity
        rows.append(new)
    row_residual = [sum(c * rows[18 - j][i] for j, c in enumerate(Q)) for i in range(size)]
    assert row_residual == [0] * size
    assert [sum(c * sum(rows[n - j]) for j, c in enumerate(Q[:n + 1]))
            for n in range(18)] == [len(roots) * p for p in P]

    # Independent per-root test, without assuming equal sphere sizes.  For
    # each root r check (M^i W)[r]=0 for i=0..size-1, W=Q applied at n=18.
    # Cayley–Hamilton for the size × size integer matrix M proves it for all i.
    def apply_to_column(v):
        return [sum(v[j] for j in children) for children in rules]

    columns = [[1] * size]
    for _ in range(18):
        columns.append(apply_to_column(columns[-1]))
    for root in roots:
        assert [sum(c * columns[n - j][root] for j, c in enumerate(Q[:n + 1]))
                for n in range(18)] == P
    residual = [sum(c * columns[18 - j][i] for j, c in enumerate(Q)) for i in range(size)]
    for i in range(size):
        assert all(residual[root] == 0 for root in roots)
        if i + 1 < size:
            residual = apply_to_column(residual)

    # The cumulative sequence B has Q B = P/(1-t). Beyond degree P=17
    # its coefficients equal P(1), also at degree 17 itself.
    assert len(P) == 18 and sum(P) == 240
    ball = []
    for column in columns:
        ball.append((ball[-1] if ball else 0) + column[roots[0]])
    rhs = -sum(c * ball[17 - j] for j, c in enumerate(Q[1:], start=1))
    assert rhs == 38568829639 and ball[17] == 38568829879
    return {"published_dump_sha256": digest, "number_of_states": size, "roots": roots,
            "sum_root_vector_residual_at_18": {"nonzero_entries": sum(bool(x) for x in row_residual)},
            "individual_roots_cayley_hamilton": {"consecutive_terms_per_root": size,
                                                  "first_index": 18, "last_index": 18 + size - 1},
            "shell_numerator": P, "shell_denominator": Q, "ball_denominator": multiply(Q, [1, -1]),
            "constant_correction": sum(P), "counterexample": {"d": 0, "n": 17,
            "true_ball": ball[17], "published_recurrence_rhs": rhs},
            "initial_ball_counts": ball[:18]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="honeycombs.zip from figshare:20713306.v1")
    args = parser.parse_args()
    print(json.dumps(check(args.archive), indent=2))
