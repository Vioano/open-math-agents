# Every matched displacement is strictly below the upper bound

For the triangular lattices in [the statement](statement/oeis-a367147.lean), every edge in a matching with displacement at most $1/\sqrt 2$ has length strictly less than $1/\sqrt 2$. The reason comes from the possible squared distances between lattice points.

Write $(m,n)$ and $(a,b)$ for the integer indices of the two endpoints. Expanding the squared distance in the Cartesian bases from the statement gives
$$
d^2=m^2+mn+n^2+a^2+ab+b^2-\sqrt 3\,(ma+na+nb).
$$
Thus $d^2=A-B\sqrt 3$ for integers $A,B$. If $B=0$, then $d^2$ is an integer. If $B\ne0$, then $d^2$ is irrational. Both possibilities exclude $d^2=1/2$.

The [Lean proof](Strict.lean) applies this observation to the matching supplied by the [upper-bound argument](proof.md). It proves the strict inequality separately at every lattice point. The supremum of infinitely many edge lengths could still equal $1/\sqrt 2$. The [finite obstruction](lower-bound.md) gives a lower bound for that supremum.
