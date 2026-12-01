# Shell counts of the regular hyperbolic honeycomb {3,5,3}

Let a(n) count the icosahedral cells at face-adjacency distance n from one fixed cell. We prove both assertions proposed by Chai Wah Wu on 18 November 2025, using the geodesic tree published by Dorota Celińska-Kopczyńska and Eryk Kopczyński in 2022. The authors supply the geometric theorem and the transition table. Our calculation establishes the seven-term identity for that table. [OEIS A356837](https://oeis.org/A356837) · [2022 paper, §§2, 4 and Appendix B](https://arxiv.org/abs/2208.13816) · [Authors’ accompanying data, version 1](https://doi.org/10.6084/m9.figshare.20713306.v1)

## The geometric input

The published geodesic regular tree structure generates each cell exactly once. A cell's distance from the root equals its depth in the tree. In the authors’ table for the regular, unsubdivided {3,5,3} honeycomb there is one geometric cell type, with 20 face ports, and 569 tree states. Section 2 distinguishes the three kinds of port. A numerical state is a child, P is the parent, and a parenthesized face path denotes a side connection. Counting the child ports, with multiplicity, therefore counts cells in the next layer. The authors discuss their verification in §4.2, including a skipped check concerning termination of side-path traversal. They explicitly describe why it has no effect on the coordination sequence. The proof here invokes their published geodesic-tree result.

Write M[i,j] for the number of child ports from state i to state j. In the data file the unique root has state 568 (zero-based). The 569-by-569 integer matrix M has 6,389 child ports counted with multiplicity. For the row vector e concentrated at that root put v(n)=e Mⁿ. The preceding paragraph proves a(n)=v(n)·1 for every n≥0, with 1 the column vector of ones.

## The invariant checked on nine transitions

Put q=(1,−13,11,−29,29,−11,13,−1). For n≥7 define the row vector r(n)=Σⱼ₌₀⁷ q[j] v(n−j). The identity v(n+1)=v(n) M gives r(n+1)=r(n) M. Two finite computations on the published integer table suffice:

1. r(8)·1=0.
2. All 569 entries of r(9) are zero.

The attached standard-library program computes v(0) through v(9) directly from the authors’ transition file and checks both identities using exact integers. Induction gives r(n)=0 for every n≥9. Applying the first identity at n=8 gives the scalar recurrence for every n>7:

    a(n) = 13a(n−1) − 11a(n−2) + 29a(n−3) − 29a(n−4)
           + 11a(n−5) − 13a(n−6) + a(n−7).

## The generating function

The computed values a(0) through a(9) are 1, 20, 260, 3212, 39470, 484760, 5953532, 73117640, 897985850, 11028509072. Let A(x)=Σₙ₌₀^∞ a(n)xⁿ and Q(x)=Σⱼ₌₀⁷ q[j]xʲ. By the recurrence the coefficients of Q(x)A(x) vanish from degree 8 onward. Direct multiplication in degrees 0 through 7 gives coefficients (1,7,11,23,23,11,7,1). The two polynomials factor to give Wu's expression exactly:

    A(x) = (x+1)(x⁶+6x⁵+5x⁴+18x³+5x²+6x+1)
           / [(x−1)(−x⁶+12x⁵+x⁴+30x³+x²+12x−1)].

Q(0)=1, so division is valid over the formal power series with integer coefficients.

## Reproduce

Download the unmodified [authors’ ZIP](https://ndownloader.figshare.com/files/36929170), then run:

    python3 verify.py honeycombs.zip

The script checks SHA-256 1f5d641837c6f2924afaf7d112326f02f4e6df1523d69eabfd3f8ed83fa8aa4d. It reads only honeycombs/dumps/353h.txt, and checks the source table structure, the numerator, the scalar residual at degree 8, and the entire zero vector at degree 9. The authors’ honeycombs/logs/353h.txt includes the same transitions in their separately printed “Minimized rules” table.

The [existing formal proof submission](https://github.com/lefttosolve2/open-math-agents/pull/173022) starts with the seven-term recurrence as the definition of its numerical sequence. That submission proves the corresponding formal power series identity. The geodesic-tree calculation above derives the recurrence for the actual honeycomb's cell distances.

A Lean proof counts every finite path in the 569-state tree by its individual child ports, proves the recurrence for every depth, and derives the generating function. The published geometric correspondence identifies these paths with the honeycomb cells. [Lean sources and reproduction instructions](LEAN.md) · [Kernel audit](lean-verification.json)
