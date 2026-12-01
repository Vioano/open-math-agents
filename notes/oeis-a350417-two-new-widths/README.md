# OEIS A350417 at strip widths 62 and 63

The largest number of complete rows is **209 at width 62** and **225 at width 63**. Each integer side length from 1 to the strip width may be used once. A square placed above the floor must have support along its entire bottom edge. Two exhaustive C++ implementations return the same maxima. An additional unit-cell checker replays their placements to verify attainment.

| Width | Maximum full rows | Plain skyline search calls | Local-valley search calls |
| ---: | ---: | ---: | ---: |
| 62 | 209 | 1,866,598,696 | 24,573,909 |
| 63 | 225 | 2,652,814,451 | 31,658,500 |

Pontus von Brömssen contributed a height-226 construction at width 61. Air-crypto subsequently published an exhaustive search proving all the tabulated optima through 61. The contribution here comprises the next two widths. [OEIS A350417](https://oeis.org/A350417) · [Air-crypto’s computation](https://github.com/lefttosolve2/open-math-agents/issues/170089#issuecomment-7314878571)

## Why the plain search proves optimality

The full-width square may be placed first. An optimum omitting it could be improved by inserting it below the stack. If it occurs higher up, its full support implies that everything below its base is filled. Exchanging this lower rectangle with the full-width square leaves a legal stack with the same filled height.

Maintain the height of each unit column. Their minimum is the number of filled rows. To improve on this minimum, every interval attaining it must eventually receive another layer. Choose the narrowest such interval, breaking ties from the left. In a completed improvement, the square covering its lower-left corner must begin exactly there and cannot extend beyond the interval. A taller neighboring column would already occupy that space, and at a wall the strip ends. This square has full support now, so its placement can be brought forward without moving any square it depends on. A proposed solution starting with arbitrary real translations is covered as well. The forced corner has integer coordinates and every available side is an integer, so the same argument applies after its placement.

The search tries every unused side that fits this corner, updates the best height at *every* visited state and backtracks. Each recursive call consumes one side. Given any taller completion, at least one branch preserves it at every forced placement. Exhaustion therefore gives an upper bound, and the stored square placements attain it.

The independent implementation stores intervals of equal height and branches at local valleys. It also rules out impossible fillings with subset sums. Its [proof and implementation notes](independent-proof.md) give the pruning argument.

## Reproduction

Run these commands in this directory. Both programs emit the width, maximum, call count and a list of bottom-left coordinates and side lengths. The plain search does more work. The two algorithms can produce the same optimal arrangement.

```sh
c++ -std=c++20 -O3 skyline.cpp -o /tmp/a350417-skyline
/tmp/a350417-skyline 62 63 > /tmp/a350417-skyline.txt
python3 check_placements.py /tmp/a350417-skyline.txt

c++ -std=c++20 -O3 independent.cpp -o /tmp/a350417-valleys
/tmp/a350417-valleys 62 63 > /tmp/a350417-valleys.txt
python3 check_placements.py /tmp/a350417-valleys.txt
```
