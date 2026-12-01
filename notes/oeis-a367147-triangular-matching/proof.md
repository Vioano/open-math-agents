# A matching at distance at most $1/\sqrt2$ between triangular grids

Let $H$ be the triangular lattice of nearest-neighbor distance one, let $U$ be
rotation by $\pi/6$ about its origin, and put $K=UH$. There exists a bijection
$f:H\longrightarrow K$ such that
$$
                \|x-f(x)\|\le 1/\sqrt2\qquad(x\in H).
$$
This answers the upper-bound question in Klaus Nagel and Hugo Pfoertner’s A367147. It is a
statement about the existence of a matching of the two infinite grids. The
specific index sequence in the entry describes a different, explicitly chosen
matching. [OEIS A367147](https://oeis.org/A367147)
· [Pfoertner’s 2023 notes](https://www.randomwalk.de/sequences/MinimumDistance.pdf)

Veit Elser had already related a twelvefold common fundamental domain to a
bijection between these very lattices. Dirk Frettlöh’s 2010 Munich lecture notes (p. 24) give a
bound of approximately $0.78867$ for a matching. We derive the conjectured
$0.70710678\ldots$ bound from the radii in Elser’s construction, as described
in the preprint by Damasco, Frettlöh and Loquias. [Elser’s 2001 Oberwolfach abstract (p. 6),
“Exceptionally symmetric fundamental domains for the root lattices in 2D”](https://publications.mfo.de/bitstream/handle/mfo/2657/Report_01_20.pdf?sequence=1)
· [Frettlöh’s lecture notes](https://www.math.uni-bielefeld.de/~frettloe/papers/show-md.pdf#page=24)
· [Damasco–Frettlöh–Loquias, Proposition 2.4](https://www.math.uni-bielefeld.de/~frettloe/papers/fdhsym.pdf#page=10)

## The radius of the common domain

Use the origin-centered compact fundamental domain $F$ from Proposition 2.4
of Damasco–Frettlöh–Loquias, attributed there to Elser. It is invariant under
$U$. Its translates by $H$ cover the plane and their interiors are pairwise
disjoint. Rotating this tiling shows that the same assertions hold with $K$.
We will need one quantitative feature of the construction described in the
proof of that proposition.

In the initial packing the centers of congruent regular dodecagons are the
points of $H$. Each subsequent packing places congruent regular dodecagons at
the vertices of those of the previous generation. The construction of $F$
selects pieces from the central dodecagon and its descendants, and takes a
limit. In particular $F$ lies in the closure of their union. Retaining only
parts of the polygons cannot increase the following bound.

Let $R_j$ denote the circumradius at generation $j$, starting with $j=0$,
and put $\theta=\pi/12$. A dodecagon of circumradius $R$ contains an open
disk of radius $R\cos\theta$ and has side length $2R\sin\theta$.
In the initial packing there is a pair of centers at distance one. The two
open inscribed disks are disjoint; hence $2R_0\cos\theta\le1$.

Now take two consecutive vertices of any generation-$j$ dodecagon. They
are the centers of two generation-$(j+1)$ dodecagons. Inside this new
packing the two open inscribed disks are disjoint. Therefore
$$
        2R_{j+1}\cos\theta \le 2R_j\sin\theta,
        \qquad R_{j+1}\le R_j\tan\theta.
$$
This estimate uses no relative-orientation assumption about the two
generations.

The center of each child is one parent circumradius away from its parent's
center. A point of an $m$th-generation descendant of the central dodecagon is
thus at distance at most $R_0+\cdots+R_m$ from the origin, by the triangle
inequality. The same closed bound applies to the limit domain. Since
$0<\tan\theta<1$, we obtain
$$
  F\subseteq \overline B(0,R),\qquad
  R=\frac{1}{2\cos\theta(1-\tan\theta)}
   =\frac{1}{2(\cos\theta-\sin\theta)}
   =\frac1{\sqrt2}.
$$
The last identity follows from
$\cos(\pi/12)-\sin(\pi/12)=\sqrt2\cos(\pi/3)=1/\sqrt2$.

## An exact matching, including boundary points

A closed fundamental domain can cover some points more than once on tile
boundaries. Here is an argument that includes every lattice point, even in
that case. The boundary $\partial F$ of the closed set $F$ is nowhere
dense. The set
$$
     E=\bigcup_{x\in H,\,y\in K} (x-y-\partial F)
$$
is a countable union of closed nowhere dense sets. By the Baire category
theorem there exist $t_j\notin E$ with $t_j\to0$. For a fixed $t_j$ join
$x$ to $y$ exactly when $x-y-t_j\in F$. Each $x$ has exactly one partner:
the $K$-translates of $F$ cover $x-t_j$, and the choice of $t_j$ puts that
point on none of their boundaries. Each $y$ likewise has just one partner
because the $H$-translates of $-F$ cover $y+t_j$ with disjoint interiors.
This gives a bijection $f_j$ with displacement at most $R+\|t_j\|$.

Choose $\|t_j\|\le1$, and enumerate the vertices of both lattices (regarded
as two labeled copies). At any single vertex, whether red or blue, all its
possible partners in these bijections belong to the opposite lattice within
distance $R+1$. This is a finite set. Successively take infinite subsequences
on which the partner of each enumerated vertex is constant, then take the
diagonal subsequence. The eventually constant partners at the two ends of
each selected edge are reciprocal, since every $f_j$ was a bijection.
They define a bijection on both entire lattices. For each fixed selected edge,
passing to the limit gives length at most $R$. This proves the claimed upper
bound without assuming that the boundary has measure zero. Determining
optimality would also require a lower bound.
