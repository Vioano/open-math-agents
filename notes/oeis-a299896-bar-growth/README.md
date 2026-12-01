# The growth series of the bar net, second vertex orbit

Let \(a_n\) count vertices of the three-dimensional **bar** net at graph distance exactly \(n\) from a vertex in its second symmetry orbit. The ordinary generating function for OEIS A299896 is

\[
\sum_{n\ge0}a_n z^n =
\frac{P(z)}{(1-z)^3\Phi_2(z)\Phi_4(z)\Phi_6(z)\Phi_7(z)^3\Phi_8(z)\Phi_{13}(z)\Phi_{14}(z)^2}.
\]

Here \(\Phi_j\) is the \(j\)-th cyclotomic polynomial. The coefficients of the degree-65 numerator \(P\), in ascending order, are

```text
1, 3, 7, 16, 28, 56, 89, 147, 218, 319, 447, 602, 804, 1028,
1300, 1599, 1936, 2299, 2674, 3077, 3444, 3847, 4167, 4517,
4757, 4996, 5123, 5201, 5215, 5095, 5005, 4685, 4520, 4015,
3838, 3205, 3030, 2357, 2204, 1570, 1456, 906, 872, 394, 472,
56, 249, -123, 151, -178, 122, -154, 120, -110, 135, -73,
130, -37, 106, -13, 72, -2, 38, 2, 10, 6
```

The reduced denominator has degree 54. This gives \(a_{128}=23\,345\), \(a_{480}=330\,709\) and \(a_{1000}=1\,420\,416\). It also gives an eventual quadratic quasipolynomial with least period 2,184. Indeed, every pole has order at most three, and the orders of the roots of unity at which poles occur have least common multiple 2,184. Both full polynomials are available as integer arrays. [Coefficients](./result.json) · [OEIS A299896](https://oeis.org/A299896)

## The graph and the starting vertex

Use the Systre key for the RCSR net **bar**. Its 96 undirected edges give a finite description of the infinite graph. A row \((u,v,h_1,h_2,h_3)\) places an edge between \((u,p)\) and \((v,p+h)\) for every \(p\in\mathbb Z^3\). There are 48 vertex labels, each of degree four. The root is label 5 at the origin, with labels starting at 1. Its first four shell sizes are 1, 4, 8, 14. The other orbit starts 1, 4, 8, 16. Exact graph search agrees with all 128 published terms. [Edge data](./edges) · [Gavrog Systre archive, bar record](https://github.com/odf/gavrog/blob/24ee946070c8ef3559cf1425c424dfea98272a6e/src/org/gavrog/apps/systre/rcsr.arc#L3633) · [Proserpio’s table](https://oeis.org/A299896/b299896.txt)

## A finite certificate for all distances

The certificate supplies 66 integer displacement vectors \(v_i\), their positive integer costs \(l_i\), and 128 three-dimensional simplicial cones forming a complete fan. Here a fan divides space into cones that meet along common faces. For a displacement \(p\in\mathbb R^3\), write

\[
p=\sum_i c_i(p)v_i,\qquad c_i(p)\ge0.
\]

Use the three rays of a cone containing \(p\), and put the other coefficients equal to zero. The coefficients agree on common faces. Each \(c_i\) is continuous and linear on each cone. The supplied integer checker verifies every one of the 8,128 cone-pair intersections and checks that all 192 two-dimensional walls are paired on opposite sides. The cones contain a chamber and its continuations through every wall, hence cover all of space. One can see this by taking a generic segment to an arbitrary chamber, avoiding intersections of walls of codimension two, and then passing to closures. [Fan](./fan.json) · [Exact fan checker](./verify_fan.py)

Set \(K=2\). For each lattice displacement \(p\), define
\[
h_i(p)=\max(0,\lceil c_i(p)\rceil-K),\qquad
b(p)=p-\sum_i h_i(p)v_i.
\]
The coefficients of \(b(p)\) in its cone are at most \(K\), so there are finitely many possible anchor points \(b\). A breadth-first search in a finite box supplies candidate anchor distances \(d_s(b)\) for the 48 labels \(s\). Extend them to every lattice point by
\[
D_s(p)=d_s(b(p))+\sum_i h_i(p)l_i.
\]

For each ray \(i\), compute \(\Delta_i\) by taking, over every cone and every allowed one-edge displacement \(e\), an integer upper bound for the absolute change of the linear form defining \(c_i\) along \(e\). Traversing the segment \([p,p+e]\) cone by cone gives
\[
|c_i(p+e)-c_i(p)|\le\Delta_i.
\]
The bounds for this graph are at most 3. The candidate distances and the changes of coordinates use only integer arithmetic. Each cone matrix has determinant 1, 2 or 4.

Check the root value and the following conditions for every label and every lattice point satisfying \(c_i(p)\le K+1+\Delta_i\) for all \(i\). At a vertex other than the root require a positive value and
\[
D_s(p)=1+\min_{(s,p)\sim(t,p+e)}D_t(p+e).
\]
At the root require zero and nonnegative neighbor values. **All 1,377,408 vertex checks pass.**

To extend this verification, choose a ray with \(c_i(p)>K+1+\Delta_i\) whenever the point is outside the checked region. At the point and at *each* neighbor the coefficient on that ray exceeds \(K+1\). Subtracting \(v_i\) from any of these points stays in its cone, keeps its anchor unchanged, and subtracts exactly \(l_i\) from its candidate distance. Translation preserves adjacency, so the entire minimum equation at the original point follows from the equation at \(p-v_i\). This step decreases \(\sum_j\lceil c_j(p)\rceil\) by one. Induction proves the equations everywhere. It also preserves positivity on the way back from the finite region.

The equations identify the actual graph distances. Every edge changes the candidate distance by at most one, giving a lower bound on the length of every path from the root. Conversely, at each nonroot vertex the minimum supplies a neighbor whose value is one less. Iteration reaches the unique zero in exactly the claimed number of edges. This argument also verifies the provisional anchor distances. A second implementation obtained them on a finite torus and independently passed the same check. [C++ verifier](./verify.cpp) · [Independent Python verifier](./independent.py)

## Summing the distance shells

At an anchor \(b\), the inverse image under \(p\mapsto b(p)\) consists precisely of
\[
b+\sum_{i:\ c_i(b)>K-1} n_i v_i,\qquad n_i\in\mathbb Z_{\ge0}.
\]
The inequality is strict. Along exactly these rays, increasing the coefficient by an integer preserves the anchor. All such rays belong to the minimal face containing \(b\), so the increments are independent and a boundary point is counted once. For each \((s,b)\) the contribution is therefore
\[
z^{d_s(b)}\prod_{i:\ c_i(b)>K-1}(1-z^{l_i})^{-1}.
\]
The finite anchor sum has 679 distinct combinations of base distance and free ray costs, grouped into 18 denominator types. Adding these rational functions over the integers and cancelling their common factor yields the displayed answer. Ordinary breadth-first enumeration supplies a separate comparison through shell 480. [Rational reduction](./series.py)

## Reproduction

Run the following commands in this directory with Python 3, a C++17 compiler, and uv. The optional file argument to the independent verifier can be the two-column table downloaded from OEIS.

```sh
python3 verify_fan.py
python3 prepare.py /tmp/bar-fan.txt
c++ -std=c++17 -O3 verify.cpp -o /tmp/bar-verify
/tmp/bar-verify /tmp/bar-fan.txt /tmp/bar-histogram.txt
uv run --script series.py /tmp/bar-histogram.txt > /tmp/bar-result.json
cmp /tmp/bar-result.json result.json
uv run --script independent.py
```

The proof of the displayed generating function uses the exact finite certificate above. The repository also contains the proposed Lean statement and separately verified Lean lemmas. The full graph certificate has not been checked by the Lean kernel. The original OEIS entry records that in 2018 it lacked a conjectured generating function. The withdrawn recurrence in its edit history gives 9 at layer two, while both bar vertex orbits have 8 vertices there. [OEIS source history](https://oeis.org/history?seq=A299896)
