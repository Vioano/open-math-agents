# Verification of the finite lower bounds

Let `empty(x,d)` mean that some legal sequence of at most `d` pours starting from `x` creates a zero. For each total `S` strictly beyond a proposed endpoint, one tuple with `empty(x,d) = false` suffices to exclude `S` from the universal `d`-move class. A witness for depth `d` also suffices for every lower depth.

`verify_finite.py` reads one supplied quadruple for each total from 4 through 22687 from [Karl Desfontaines’s original calculation table](https://oeis.org/A383586/a383586_1.txt). The input SHA-256 is `2a3dcf3c5964b046af0e660cdfc120b5c2bfa50e8cac70c320b9813d4ae4e6b4`. For each total it takes the largest `d` whose proposed endpoint is smaller, and sends this depth and the quadruple to `verify_lower.cpp`. The same driver reads each total from 22688 through 54490 exactly once from `extension.tsv` at depth 10. It checks the file boundaries, the ordering, and the sum of the four entries. The verifier recomputes nonreachability for each row. The reported diameters in the original table are used only as an input consistency check.

## Why the point verifier is exact

At a nonzero state and positive depth, equal entries empty a vessel in one pour. Otherwise an unordered pair uniquely determines its legal direction. The depth-first search explores all six pairs, with the following two reductions.

1. Two consecutive pours on disjoint pairs commute. Among the shortest successful words choose the lexicographically least word in the six unordered pair labels. It has no consecutive decreasing disjoint pair, since swapping that pair preserves legality and the resulting state. The pruning discards only words with such an inversion.
2. At five remaining moves, any reachable zero is the vanishing of an integer linear form on the current four coordinates. Start with the four coordinate rows. Pulling a row `h` back through the pour `i ← 2i, j ← j−i` replaces `h[i]` by `2*h[i]−h[j]`. Generate all such rows through depth five, allowing both directions independently of the current state. Divide by the gcd and orient the first nonzero coefficient positively. These transformations preserve the zero set, and pulling back never produces the zero row because the pour matrix is nonsingular. A row with all coefficients nonnegative cannot vanish on a positive tuple. The resulting 7395 mixed-sign rows therefore contain every possible certificate of a terminal zero.

For efficient exact evaluation the checker indexes those rows modulo 61. Positive tuples with every coordinate divisible by 61 can be divided by 61. Permutation invariance of the set of rows permits moving a nonzero residue to the fourth coordinate. Dividing all residues by that coordinate gives the projective chart `(u,v,w,1)` over the field of 61 elements. The bucket contains precisely the rows on which this chart evaluates to zero modulo 61. A vanishing integer dot product must occur in this bucket. Every candidate dot product is subsequently evaluated in integers. When no integer dot product vanishes the five-move suffix is impossible. When at least one vanishes, the full legal search resumes. Thus allowing illegal orientations in the linear preprocessing cannot produce a false nonreachability or a false reachability conclusion.

The implementation uses a signed 64-bit accumulator for exact dot products and restricts totals to at most 100,000,000. Each accepted legal move preserves the total, so individual nonnegative coordinates fit in signed 32-bit integers. The actual finite certificate uses totals no larger than 54490.

## Reproduce

Run the following commands from the directory containing `verify_lower.cpp`, supplying the unmodified original table at the path in `author_table`.

```sh
author_table=/path/to/a383586_1.txt
c++ -std=c++17 -O3 verify_lower.cpp -o /tmp/a383586-lower
python3 verify_finite.py "$author_table" extension.tsv /tmp/a383586-lower
```

The expected domain contains 54487 rows. As an independent small-instance test, reverse breadth-first search in the complete graph of sorted quadruples for each `S` from 4 through 65 agreed with the point verifier on all 42746 tuples using a reproducibly chosen depth between zero and ten per tuple. It included both already-empty and positive starts and checked both reachability outcomes after permuting the vessel labels. The check found 36512 reachable cases and 6234 cases with no path within the tested depth. Reproduce it with `python3 check_small.py /tmp/a383586-lower`.

## Frozen run

The published extension in this project has SHA-256 `3f5e67c3b50d57aaba9500fb1d5caca8134dbec19fd830c32b0b21e49c609222`. The full driver run with the original author table and this extension reported `rows 54487 failures 0 seconds 56.3468` and exited successfully. The tested `verify_lower.cpp` has SHA-256 `c10875bc7aaf3696a8bb947c190887f24d9d0f3beba14fbcc1b882ff16527366`. The endpoint computations and the proof for all totals starting at 54491 are documented separately in the sibling directories.
