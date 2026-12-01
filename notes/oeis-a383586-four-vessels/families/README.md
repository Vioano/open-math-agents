# One-parameter lower-bound certificates

Write the initial tuple as $(a,b,c,S-a-b-c)$, where the first three positive integers are fixed and the integer total `S` varies. A proposed pour from the larger of two entries to the smaller sends the smaller value `u` to `2u` and the larger value `v` to `v-u`. It is legal precisely when `v-u ≥ 0`. Thus each entry after a fixed list of labeled pours is affine in `S`, and the totals for which the whole list is legal form an interval of integers.

At a positive state the only way to create a zero on the next pour is to select two equal entries. At each node the checker tests all six equalities. An identically zero difference covers the node's entire interval. A difference with nonzero slope contributes its integer root when the root belongs to the interval. If moves remain, the checker intersects the interval with each legal orientation and recursively examines the resulting tuple. If a path has already reached zero, its total was recorded at the previous equality. Induction on the number of moves therefore gives exactly the totals for which this family can empty within the requested budget. Taking intersections across families gives precisely the totals for which every listed family can empty. Each total outside the intersection has a certified hard tuple.

## Why the infinite range has a finite check

Consider a row of four coefficients applied to the original tuple. Pulling it back through one pour with smaller entry `i` and larger entry `j` changes only coefficient `i`, from `u` to `2u-v`, where `v` was coefficient `j`. The diameter of the five numbers comprising the four coefficients and zero can grow by at most a factor of two. The initial comparison between two entries has coefficients `1,-1,0,0` up to permutation and diameter two. Every equality or inequality examined in a budget of `d` moves takes place after at most `d-1` earlier pours. All four coefficients of each comparison consequently have magnitude at most `2^d`.

Set `q = a+b+c`. A comparison is the sign of `h₄(S-q) + h₁a + h₂b + h₃c`. If `h₄ = 0`, its sign is independent of the total. Otherwise every root lies at or below `(2^d+1)q`. At and beyond the integer `(2^d+1)q+1`, every comparison along every candidate path has constant sign. The checker tests that integer once and extends its outcome to the entire tail. All operations on the certificate use signed integer arithmetic.

## Run

Build `check.cpp` with a C++20 compiler and run it from this directory.

```sh
c++ -std=c++20 -O3 check.cpp -o /tmp/pour-families
/tmp/pour-families 54491 10 triples.tsv /tmp/pour-uncovered.tsv
```

Each output row is an inclusive interval of totals that still need an individual witness. The last line of standard output gives the maximum outstanding total. The supplied eight triples give an empty output file. The adjoining certificate covers all smaller totals with individual witnesses.
