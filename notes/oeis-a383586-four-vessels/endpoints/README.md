# The eleven finite diameters

For each listed total, we enumerated every unordered quadruple of nonnegative integers and found its minimum distance to an empty vessel. At total 17,496, all 37,224,262,153 quadruples empty within ten moves. Exactly 6,528,685 require ten moves. The first vessel can already be empty at total 3, and every quadruple of this total has at least one zero.

The counts in [layers.csv](layers.csv) are cumulative. For each total the count first reaches the number of states at the claimed depth. The quadruples in [witnesses.csv](witnesses.csv) were also checked by a separate forward breadth-first search from each witness. For totals 1,180 and 2,876 a portable CPU implementation independently reproduced every layer count.

## How the computation works

Write the sorted state as `a ≤ b ≤ c ≤ d` with sum `S`. For each pair `(a,b)`, the legal values of `c` range from `b` to `⌊(S−a−b)/2⌋`. The fourth value is then determined. These rows partition all unordered states. Relabeling preserves every legal move, so the quotient under permutations preserves distance to a zero.

Let `R[k]` contain the states that can empty a vessel within `k` moves. Initially these are exactly the states with `a=0`. To compute a new layer forward, for each state try all six unordered pairs. On sorted values `x ≤ y`, the move replaces the pair by `2x,y−x`. A state belongs to the next layer if it already belongs or some successor belongs. Equivalently, generate predecessors from every state in the current layer. For any positive even entry `2x` and another entry `z`, replace the pair by `x,z+x`. This lists every predecessor that changes the state. A move doubling zero leaves the state unchanged.

The Metal program uses predecessor generation on sparse layers and successor lookup on denser layers. Both implement this same recurrence and read the previous layer independently of additions to the next layer. Each row has its own 32-bit-word-aligned storage. The portable program expands one BFS frontier at a time and stores the first depth at which it reached each state.

## Reproduce

On macOS with Apple Silicon, run these commands from this directory.

```sh
clang++ -O3 -std=c++17 -fobjc-arc -framework Foundation -framework Metal metal_check.mm -o /tmp/pour-metal
/tmp/pour-metal layers.metal 17496 10
```

On an Apple M5 Pro, this run took 39.52 seconds and used a peak resident set of 9.52 GB. Each of its two bitmaps occupied 4,677,787,428 bytes. The program returns failure if all states first become reachable at a depth other than the supplied expectation.

The independent portable checks require a C++17 compiler.

```sh
c++ -O3 -std=c++17 cpu_reference.cpp -o /tmp/pour-reference
/tmp/pour-reference 2876 8
c++ -O3 -std=c++17 check_witnesses.cpp -o /tmp/pour-witnesses
/tmp/pour-witnesses
```

The CPU layer verifier uses one byte per state. The forward witness search explores only states reachable from its initial quadruple.

## Earlier calculations

Karl Desfontaines posted diameter, number of visited states, time, and a maximizing quadruple for each total from 4 through 22,687. The file records 18.9891 seconds at total 17,496. It does not specify the equipment or executable. The implementation here was written independently. [Desfontaines’s table](https://oeis.org/A383586/a383586_1.txt) · [OEIS A383586](https://oeis.org/A383586)

Gerold Jäger and Tuomo Lehtilä defined the double-pouring problem and studied the smallest total admitting a given distance as well as the largest total with a fixed worst-case distance. A largest-total claim also requires excluding every greater total. This directory checks the eleven endpoint equalities. [Jäger and Lehtilä, 2025](https://arxiv.org/abs/2504.03039)
