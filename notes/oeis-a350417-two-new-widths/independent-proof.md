# Two further values of the square-stacking sequence

The exhaustive search gives **a(62) = 209** and **a(63) = 225**. Here the height is the number of complete rows from the bottom, and each integral square side from 1 through the strip width is available at most once. The drawings in the original entry illustrate the rules. Pontus von Brömssen gave a 226-row construction for width 61. A subsequent public computation by @Air-crypto proves every tabulated optimum through width 61. The two values here extend that range. [OEIS A350417](https://oeis.org/A350417) · [Earlier exhaustive computation through 61](https://github.com/lefttosolve2/open-math-agents/issues/170089#issuecomment-7314878571)

## Why the search is exhaustive

Place the square as wide as the strip at the bottom. If it was absent from an optimal stack, inserting it underneath would improve the height. If it was present higher up, the part below it is a completely filled rectangle by the support rule. Swap that rectangle and the full-width square. Every support in both parts is retained and the total filled height is unchanged.

Store the upper boundary as maximal flat runs, each with its width and height. At any node the smallest height is attained by a real placement and supplies a lower bound B. We need only search for an extension whose minimum height exceeds B.

Call a run a valley when its neighbors have greater heights, allowing the strip walls as endpoints. Consider any valley at height y≤B. In a successful extension, a horizontal strip immediately above y must be filled over the entire width of the valley. Each square in that strip must sit at y; it cannot cross either end of the valley because its neighbor is already occupied above y, or the strip ends at a wall. Its bottom-left square is therefore flush with the left end. This reasoning also applies to a placement initially allowed to use real translations. Starting at integral coordinates with integer side lengths produces integral endpoints for every forced placement.

Consequently the valley width must equal a subset sum of the remaining distinct side lengths. At each call test this for all eligible valleys, using the same set of available sizes for the separate necessary tests. If any test fails, no improving extension exists. Otherwise choose the narrowest eligible valley, breaking ties from the left, and try every available square side that fits at its left edge. After choosing a side, the remaining gap must be a subset sum of the other side lengths. This second necessary test can eliminate moves before recursion. The search does not require that different valleys can actually be filled by disjoint subsets for this pruning step.

Whenever the stack's minimum exceeds B, update B and reselect valleys. When a global minimum is at most B it furnishes at least one eligible valley. Every retained branch places a previously unused side, so there are at most n−1 further placements. For every feasible improvement, at least one branch places its actual bottom-left square at each forced step. This proves the upper bound upon exhaustion.

## Integer implementation and witnesses

The small table records subset sums of the available sides 1 through 16. For each remaining usable side d the update is `sums |= sums << d`. Since 62 and 63 bound every requested width, a 64-bit unsigned word retains all relevant sum positions. The mask of available sizes uses bit d−1, so both widths fit. The program never shifts a word by 64. Its local-valley search uses run lengths and tests several unfinished levels at once.

| Strip width | Maximum full rows | Search calls | Distinct squares in returned witness |
| --- | ---: | ---: | ---: |
| 62 | 209 | 24,573,909 | 24 |
| 63 | 225 | 31,658,500 | 22 |

Reclassification immediately after a new best is discovered is included in the search-call counts. The witnesses are lists of triples (x, y, side) from the bottom left. The separate cell-based verifier checks support along the whole bottom edge, bounds, unique side lengths, non-overlap, and the exact number of filled bottom rows.

```sh
c++ -std=c++20 -O3 independent.cpp -o /tmp/a350417
/tmp/a350417 62 63 > /tmp/a350417-witnesses.txt
python3 check_placements.py /tmp/a350417-witnesses.txt
```
