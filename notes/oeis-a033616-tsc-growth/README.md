# The T1 coordination sequence of the TSC zeolite

Let \(a_n\) count the vertices at distance \(n\) from the T1 base vertex in the TSC net of tschörtnerite. The certificate below proves Colin Barker's 2015 generating function for every shell. It uses the 96 vertex labels, primitive face-centered cubic translations and actual adjacency table in ColeBallard's [proposed Lean statement](https://github.com/ColeBallard/open-math-agents/blob/e845b0f7fc4debe29dacc3fa59422e774741baf6/statements/oeis-a033616.lean). The statement uses a graph constructed from the [IZA framework](https://europe.iza-structure.org/IZA-SC/material_tm.php?ID=240). The file `edges` contains its 192 unoriented edge orbits. The label in `edges` is one-based, with T1 at label 1. Each row \(i,j,x,y,z\) joins \((i,p)\) to \((j,p+(x,y,z))\) for every lattice point \(p\).

Put \(F(X)=\sum_{n\ge0}a_nX^n\). In the notation of [Irvine, p. 50](https://oeis.org/A008000/a008000_1.pdf#page=50), the result is
\[
 F(X)=\frac{H(X)}{(1-X^7)(1-X^9)(1-X^{10})}.
\]
The coefficients of the degree-26 polynomial \(H\), in increasing degree, are

    1,4,9,16,25,37,53,73,95,115,130,139,143,144,143,139,130,115,95,73,53,37,25,16,9,4,1.

In lowest terms \(F=P/Q\), where both polynomials have degree 23. Their coefficients, from the constant upward, are

    P = [1,2,3,5,7,10,14,18,21,23,24,24,24,24,23,21,18,14,10,7,5,3,2,1]
    Q = [1,-2,2,-1,0,0,1,-3,4,-4,2,0,0,-2,4,-4,3,-1,0,0,1,-2,2,-1].

## Certificate for the distance on the infinite graph

1. The 50 integer rays \(v_i\) and their positive costs \(l_i\) are in `fan.json`. The listed 96 three-dimensional cones form a complete simplicial fan. Each triple of generators has determinant one. To certify the fan, `verify_fan.py` checks each orientation, each common face, all 4,560 pairwise cone intersections and the two opposite incident cones along every wall. The cones cover space: a generic segment from a cone interior to any open complementary region would have to cross a wall with a cone on either side. On the cones containing \(i\), let \(h_i(p)\) be the barycentric coordinate of \(v_i\) in \(p\), and put it equal to zero on the other cones. These definitions agree on shared faces. In particular, \(h_i(p)\) is a nonnegative integer for integral \(p\).

2. Clip the coordinates at two. Define \(k_i=\max(0,h_i(p)-2)\), \(b(p)=p-\sum_i k_i v_i\), and \(w(p)=\sum_i k_i l_i\). There are exactly 1,445 distinct anchors \(b\). For each anchor and label \(s\), get an integer \(B(b,s)\) by breadth-first search on an auxiliary finite torus. Consider \(D(p,s)=B(b(p),s)+w(p)\). The next step verifies the proposed integers directly.

3. For each ray, bound the change of \(h_i\) along every edge translation by \(\delta_i\). The verifier takes the largest absolute dot product of an edge translation with the gradients of \(h_i\) on all cones. The bound holds across a wall by subdividing a straight segment at wall crossings. Suppose some \(h_i(p)>3+\delta_i\). At the center and every neighbor, the \(i\)-coordinate is then strictly bigger than three. Translating the center and all four neighbors by \(-v_i\) keeps each point in one of its original cones and subtracts one from its \(i\)-coordinate. All other coordinates and all anchors stay fixed. All five predicted distances decrease by \(l_i\). Thus the Bellman equality at this vertex follows from the one at its translate. Each step decreases \(\sum_i h_i(p)\) by one and never enters the exceptional root from outside the bounds. It suffices to test the vertices with every \(h_i(p)\le 3+\delta_i\). This leaves **1,243,872 vertex tests**, all passed. The root alone has value zero. Every other vertex has positive value exactly one more than the minimum among its neighbors. Following descending neighbors gives a path to the root of length \(D\). The same equalities and symmetry of the edges show that no shorter path exists.

4. For each anchor \(b\), its preimages are uniquely the points \(b+\sum_{i:h_i(b)=2} n_i v_i\), where all \(n_i\) vary independently over nonnegative integers. This follows by taking those coordinates in a cone containing \(b\); each free coordinate is positive there, so its ray belongs to the minimal face of \(b\). The formula remains in that face and clipping recovers \(b\). The resulting contribution of \((b,s)\) is
\[
 X^{B(b,s)}\prod_{i:h_i(b)=2}(1-X^{l_i})^{-1}.
\]
Grouping gives twelve different weight lists and 540 nonzero coefficients for their numerator polynomials. Exact addition and cancellation over the integers yields the displayed \(P/Q\).

## A direct formula for the distance

The TSC distance also admits a maximum of 96 affine functions. This gives a second proof of the shell formula. For each maximal cone \(c\), solve \(g_c\cdot v_i=l_i\) on its three generators. The integer gradients satisfy \(g_c\cdot v_j\le l_j\) on every ray. On the finite quotient, choose a label potential \(\phi_c\) with \(\phi_c(0)=0\) and \(\phi_c(t)-\phi_c(s)+g_c\cdot \delta\le1\) for every edge from label \(s\) to \(t\) with shift \(\delta\). The script obtains the 96 potentials on the reweighted graph and verifies all 36,864 edge inequalities. Telescoping along any walk bounds its length from below by
\[
 M(p,s)=\max_c\{g_c\cdot p+\phi_c(s)\}.
\]

For every anchor and label \((b,s)\), a maximizing face also satisfies \(g_c\cdot v_i=l_i\) for *every* free ray of the anchor simultaneously. Thus \(M\) increases by exactly the sum of the ray costs throughout that chart. To attain the bound at an anchor, the independent verifier constructs paths from anchors along legitimate graph edges on which \(M\) drops by one per step and reaches the root. Their union uses 143,522 vertices, including 4,802 auxiliary vertices. The 50 paths to \((v_i,0)\) have lengths \(l_i\). To reach any vertex, concatenate translated copies of these root-label paths and then a translated path to the anchor. This attains \(M(p,s)\) everywhere. The script sums the resulting chart series, obtaining the same fraction using integer polynomial arithmetic.

## The Sloane–Zimmermann recurrence

Let \(E\) denote the forward shift and let \(R=\Phi_5\Phi_7\Phi_9\Phi_{10}\), a reciprocal polynomial of degree 20. Since \(Q=(1-X)^3R\), we have \(S(n)=R(E)a_n=[X^{n+20}]P/(1-X)^3\). For \(n\ge1\), expanding gives \(S(n)=4(38n^2+760n+4553)\). Indeed the expansion is the sum of \(P_j\binom{n+22-j}{2}\); for these \(n\), all missing tail contributions vanish. Collect the 22 shift coefficients in the [OEIS recurrence](https://oeis.org/A033616). Its left side is exactly
\[
 n\big((38n^2+760n+4553)S(n+1)-(38n^2+836n+5351)S(n)\big).
\]
It therefore vanishes for all \(n\ge1\), and at zero the prefactor gives the result.

## Reproduction and prior work

Run `python3 verify_fan.py`. An optional path to the original Lean statement checks all 384 directed neighbors against its table. Run `uv run --script verify_distance.py`; an optional path to the [OEIS b-file](https://oeis.org/A033616/b033616.txt) also compares all 1,001 published coefficients. The first command uses Python's standard library. The second uses NumPy for integer arrays and SymPy for exact polynomial arithmetic. The independent supporting-function proof runs with `uv run --script verify_support.py` using NumPy. To recover the labeled graph from crystallography, run `python3 verify_cif.py TSC.cif statement.lean` with the [IZA CIF](https://europe.iza-structure.org/IZA-SC/cif/TSC.cif) and pinned statement above. It recovers all 192 edge orbits from the 384 T atoms, 768 O atoms, and their exact integer coordinate representatives.

Barker supplied the rational function on December 19, 2015. Sloane recorded the recurrence suggested by Zimmermann in 2018, and Irvine tabulated the same generating function that year. The [1996 paper of Grosse-Kunstleve, Brunner and Sloane](https://neilsloane.com/doc/ac96cs/) explicitly describes its generating-function results as empirical. IZA approved TSC in [March 1998](https://www.iza-structure.org/IZA-SC_FTC_list.php). The [general quasipolynomial theorem of Nakamura et al.](https://journals.iucr.org/a/issues/2021/02/00/pl5008/) establishes eventual quasipolynomial behavior for crystals; the calculation above supplies the specific series from shell zero. ColeBallard provided the concrete statement and comparisons with both T-site b-files.

## Independent verification records

The `review` directory contains the independent series calculation, the affine-certificate checker, the complete finite witnesses, and run logs. Two large witness tables use lossless XZ compression. Run `xz -dk review/support/*.xz` and then `(cd review && shasum -a 256 -c MANIFEST.sha256)` to verify the exact review files. [Independent review and reproduction commands](review/README.md)
