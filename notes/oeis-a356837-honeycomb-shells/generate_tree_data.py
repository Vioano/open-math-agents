"""Generate Lean's transposed port table and nine finite witness layers."""
import sys
from pathlib import Path
from verify import read_tree


def encode_digits(digits, bits):
    return sum(value << (i * bits) for i, value in enumerate(digits))


def literal(number):
    return hex(number)


def chunked_list(items, per_line=8):
    return "#[\n  " + ",\n  ".join(", ".join(items[i:i + per_line])
        for i in range(0, len(items), per_line)) + "\n]"


def generate(archive):
    root, children = read_tree(archive)
    incoming = [[] for _ in children]
    for i, row in enumerate(children):
        for j in row:
            incoming[j].append(i)
    predecessor_words = [encode_digits([i+1 for i in parents], 10) for parents in incoming]
    layers = [[int(i == root) for i in range(len(children))]]
    for _ in range(9):
        layers.append([sum(layers[-1][i] for i in parents) for parents in incoming])
    bits = max(v.bit_length() for row in layers for v in row)
    words = [[encode_digits(layer[s:s+16], bits) for s in range(0, len(layer), 16)]
             for layer in layers]
    header = '''import Std

/-! Integer data from Celińska-Kopczyńska and Kopczyński’s regular
{3,5,3} honeycomb tree, Figshare DOI 10.6084/m9.figshare.20713306.v1.
Regenerate with generate_tree_data.py on the original archive. Each incoming
row lists one item per child port, preserving repeated state indices. -/
namespace A356837.TreeData
'''
    output = [header, 'def predecessorWords : Array Nat := ' + chunked_list(list(map(literal, predecessor_words))),
         f'def predecessorFuel : Nat := {max(map(len,incoming))}',
         f'def bitsPerCount : Nat := {bits}',
         'def witnesses : Array (Array Nat) := '+chunked_list([chunked_list(list(map(literal,row))) for row in words], 1),
         'end A356837.TreeData\n']
    return '\n\n'.join(output)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 generate_tree_data.py honeycombs.zip')
    print(generate(Path(sys.argv[1])), end='')
