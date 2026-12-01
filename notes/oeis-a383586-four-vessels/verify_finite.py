"""Check the domain and the numerical nonemptying witnesses for every finite total."""

import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
ENDPOINTS = (3, 9, 19, 39, 86, 204, 472, 1180, 2876, 6880, 17496)
AUTHOR_SHA256 = "2a3dcf3c5964b046af0e660cdfc120b5c2bfa50e8cac70c320b9813d4ae4e6b4"
AUTHOR_LINE = re.compile(r"(\d+);(\d+);[^;]+;[^;]+;\((\d+),(\d+),(\d+),(\d+)\)")


def earlier_rows(source):
    data = source.read_bytes()
    if sha256(data).hexdigest() != AUTHOR_SHA256:
        raise ValueError("The input differs from the cited Desfontaines table.")
    previous = 3
    for line in data.decode().splitlines():
        match = AUTHOR_LINE.fullmatch(line.strip())
        if not match:
            if line.strip() and not line.startswith("S;Diameter;"):
                raise ValueError(f"Unrecognized source line {line!r}")
            continue
        total, recorded_distance, *vessels = map(int, match.groups())
        depth = max(i for i, end in enumerate(ENDPOINTS) if end < total)
        if total != previous + 1 or recorded_distance <= depth or sum(vessels) != total:
            raise ValueError(f"Inconsistent source witness at {total}")
        yield (total, depth, *vessels)
        previous = total
    if previous != 22687:
        raise ValueError(f"The source ended at {previous}, expected 22687.")


def extension_rows(source):
    previous = 22687
    for line in source.read_text().splitlines():
        row = tuple(map(int, line.split()))
        if len(row) != 6 or row[:2] != (previous + 1, 10) or sum(row[2:]) != row[0]:
            raise ValueError(f"Invalid extension row after {previous}")
        yield row
        previous = row[0]
    if previous != 54490:
        raise ValueError(f"The extension ended at {previous}, expected 54490.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("author_table", type=Path)
    parser.add_argument("extension", type=Path)
    parser.add_argument("verifier", type=Path, help="compiled verify_lower.cpp")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(tmp) / "witnesses.tsv"
        with data.open("w") as output:
            for rows in (earlier_rows(args.author_table), extension_rows(args.extension)):
                for row in rows:
                    print(*row, file=output)
        subprocess.run([args.verifier.resolve(), data], check=True)


if __name__ == "__main__":
    main()
