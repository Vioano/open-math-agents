# Independent computational review

The eleven endpoint equalities and the lower bounds at larger totals fit together without a gap. For each finite total, checking the largest depth whose endpoint is strictly smaller also excludes every smaller depth. This conclusion uses the lower-bound verifier's full-table run and the independent checks below.

| Totals, inclusive | Certificate | Independent check |
|---|---|---|
| 4–22,687 | Desfontaines' published table | All 22,684 totals occur once and in order. Each quadruple has the indicated sum. The assigned depth is the largest one whose endpoint has passed. |
| 22,688–54,490 | `extension.tsv` | All 31,803 totals occur once and in order. Every quadruple has positive entries with the indicated sum and depth 10. |
| 54,491 and above | Eight affine families | A clean build of `families/check.cpp`, run with first total 54,491 and depth 10, reported eight families and zero remaining intervals. The output file was empty. |

The SHA-256 hashes were `2a3dcf3c5964b046af0e660cdfc120b5c2bfa50e8cac70c320b9813d4ae4e6b4` for Desfontaines' table and `3f5e67c3b50d57aaba9500fb1d5caca8134dbec19fd830c32b0b21e49c609222` for the extension. The two finite ranges contain 54,487 distinct totals. [Original table](https://oeis.org/A383586/a383586_1.txt)

### Endpoints

An independent partition count, using the coefficient of $x^S$ in $\prod_{j=1}^4(1-x^j)^{-1}$, reproduced the state total at every endpoint. Every layer count in `endpoints/layers.csv` matched the corresponding execution log. A separate forward recurrence on all sorted quadruples reproduced every layer at totals 3, 9, 19, 39, 86 and 204. A fresh build of the forward witness search reproduced the claimed minimum distance at all eleven endpoints. For total 17,496 the exhaustive execution log reached 37,217,733,468 states by depth nine and all 37,224,262,153 by depth ten. The large exhaustive runs were reviewed from their code and logs.

### Lower-bound searches

An independent depth-first search sorted the four entries and tried every one of the six legal pairs. It used no modular filter or commuting-pair pruning. At depth ten it confirmed nonreachability for the witnesses at totals **17,497, 22,687, 22,688, 22,904, 22,984, 24,652 and 54,490**, plus the tail-boundary witness $(24,79,5587,48801)$ at total **54,491**. The full 54,487-row search was assigned to the separate verification run.

The modular filter retains every possible terminal zero. A legal suffix pulls an output coordinate back to a nonzero integer linear form, and an integer zero must also vanish in the chosen residue chart. After filtering, candidate forms are tested over the integers and candidate paths are tested by legal moves. The pruning of adjacent decreasing disjoint pairs preserves a lexicographically least shortest successful path because those pours commute.

For the infinite range, each candidate path has affine vessel amounts and linear legality inequalities. The last successful pour at a positive state starts with equal amounts. The checker tests all six equalities and explores both legal orientations. Pulling a comparison back through a pour at most doubles the diameter of its coefficients together with zero. This bounds all possible changes of sign below the finite cutoff proved in the [family checker notes](families/README.md).
