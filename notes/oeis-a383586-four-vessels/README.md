# Last four-vessel totals at diameters zero through ten

A legal pour chooses two vessels with amounts $u\le v$ and replaces their amounts with $2u$ and $v-u$. Let $D(S)$ be the maximum, over four nonnegative integer amounts summing to $S$, of the minimum number of pours needed to empty a vessel. The following table gives the last total having each indicated diameter. It also gives the last total having diameter *at most* the indicated value for these eleven depths.

| Moves $d$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Last total $L_d$ | 3 | 9 | 19 | 39 | 86 | 204 | 472 | 1,180 | 2,876 | 6,880 | 17,496 |

In particular, every distribution of 17,496 units among four vessels admits an emptying in at most ten pours. For every greater total one can choose a distribution that survives ten pours. Equalities at the eleven totals and strict lower bounds for all greater totals prove Karl Desfontaines' conjecture as stated in A383586. [Original conjecture](https://oeis.org/A383586) · [Statement on Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a383586.lean)

## Exact finite diameters

Permuting vessel labels preserves the legal moves and the target. For a given total, enumerate the quadruples $a\le b\le c\le e$ with $e=S-a-b-c$. At level zero, mark exactly the quadruples with $a=0$. The marked set at level $k+1$ is the union of the level-$k$ set with all its one-step predecessors. In the reverse direction a current even value $x$ and a different vessel containing $y$ give the predecessor pair $(x/2,y+x/2)$. The smaller entry can legally double to $x$ and the larger one loses $x/2$. This formula recovers every predecessor up to permutation. Equivalently, enumerate the six possible pairs in a given state and test membership of a successor in the preceding level. These recurrences generate exactly the states that can empty within the stated budget.

At each of the eleven totals, the recorded level $d$ includes every state. When $d>0$, the previous level omits at least one state. At the largest endpoint, level nine contains 37,217,733,468 of 37,224,262,153 states. The remaining 6,528,685 states enter at level ten. A separate forward search finds exact distance ten for $(4079,4242,4259,4916)$. The other ten endpoints have the same exhaustive checks and individual distance witnesses. [Counts by level](endpoints/layers.csv) · [Endpoint witnesses](endpoints/witnesses.csv)

## Witnesses at each intervening total

For $4\le S\le22{,}687$, use Desfontaines' published quadruple for $S$. The witness checker independently verifies that it cannot empty within the largest $d$ with $L_d<S$. For the next 31,803 totals, from 22,688 through 54,490 inclusive, the accompanying table gives a quadruple with sum $S$ that survives ten moves. Every row is checked independently of the search that discovered it. [Original witness table](https://oeis.org/A383586/a383586_1.txt) · [Extension](extension.tsv) · [Contiguous-domain check](verify_finite.py)

The forward search in `verify_lower.cpp` explores the six legal choices. Disjoint pairs commute, so a successful word has a lexicographically least representative with its adjacent commuting pairs in increasing order. To reject a five-move suffix quickly, pull coordinate rows backwards through all choices of orientation. For a pair with smaller entry $i$ and larger entry $j$, the pullback replaces $h_i$ by $2h_i-h_j$ and leaves the other coefficients fixed. If a suffix could create a zero, at least one resulting row annihilates the current tuple. A modulo-61 index lists candidates for this equality. Their dot products are evaluated over the integers and every surviving possible suffix is tested with the legal integer moves. This filter only discards branches without a zero-producing word. [Finite verifier](verify_lower.cpp)

## All larger totals

For every $S\ge54{,}491$, one of eight fixed triples $(a,b,c)$ gives a hard state $(a,b,c,S-a-b-c)$. After a fixed sequence of labeled moves, each entry is an affine function of $S$. The legality inequalities therefore restrict $S$ to one integer interval. An equal pair, which permits the final emptying move, contributes either the entire interval or a single integer total. Enumerating the legal branches up to ten moves gives the exact union of totals that can empty for each family. The intersection of those eight unions on $[54{,}491,\infty)$ is empty.

For a given triple all comparisons have constant sign when $S>(2^{10}+1)(a+b+c)$. Thus each family's apparent infinite search is finite. The coefficient proof, exact division rules and full check are included. [Proof of the cutoff and interval algorithm](families/README.md) · [Eight triples](families/triples.tsv) · [Checker](families/check.cpp)

The three ranges cover all totals in the conjecture. The antecedent finite computations and contributions on the platform are credited separately. [Sources](sources.md)

## Reproduce

The numerical checks use integer operations and a C++20 compiler. Start in this directory. The original table is pinned by SHA-256 in the domain checker.

```sh
curl -fL https://oeis.org/A383586/a383586_1.txt -o /tmp/pour-original.txt
c++ -std=c++20 -O3 verify_lower.cpp -o /tmp/pour-lower
python3 verify_finite.py /tmp/pour-original.txt extension.tsv /tmp/pour-lower
c++ -std=c++20 -O3 families/check.cpp -o /tmp/pour-families
/tmp/pour-families 54491 10 families/triples.tsv /tmp/pour-uncovered.tsv
```

The finite verifier checks 54,487 rows with zero failures. The family checker reports eight families and zero remaining intervals. The endpoint directory includes the Metal and portable CPU implementations and commands to reproduce the cumulative counts. [Endpoint reproduction](endpoints/README.md) · [Finite-verifier details](finite-verification.md)
