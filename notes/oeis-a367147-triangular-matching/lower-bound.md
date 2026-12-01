# A finite obstruction for the triangular grids

Let $H=\mathbb Z(1,0)+\mathbb Z(1/2,\sqrt3/2)$ and let
$K=\mathbb Z(\sqrt3/2,1/2)+\mathbb Z(0,1)$ be its rotation through $30^\circ$.
Write $M$ for the infimum, over bijections $H\to K$, of the largest displacement
(the supremum if it is not attained). Four points already imply
$$
   M\ge\sqrt{(10-5\sqrt3)/3}=0.6682679009\ldots .
$$
A 31-point version gives $M\ge\sqrt{(88-50\sqrt3)/3}=0.6825099807\ldots$.

## Four points and three possible partners

Temporarily shift $K$ by $t=(1/\sqrt3,0)$. The vertices of a blue unit equilateral triangle are now
$$
   (1/\sqrt3,0),\qquad (-1/(2\sqrt3),1/2),\qquad (-1/(2\sqrt3),-1/2).
$$
Its centroid is the red origin. Use the origin and the three red points
$(1,0),(-1/2,\sqrt3/2),(-1/2,-\sqrt3/2)$. Both sets are invariant under rotation
by $120^\circ$ about the origin.

Put $\rho=\sqrt{(5\sqrt3/6-1)^2+1/4}<1$. Every blue point has coordinates
$(1/\sqrt3+a\sqrt3/2,a/2+b)$ for integers $a,b$. At distance strictly below
$\rho$ from the origin, only columns $a=0,-1$ are possible. In those columns the
only points with height of absolute value less than one are the three displayed vertices.

For the red point $(1,0)$, columns $a\le-1$ or $a\ge2$ are at horizontal distance
greater than one. In column $a=0$, only $b=0$ can occur. In column $a=1$, all
heights have absolute value at least $1/2$, and the horizontal distance is
$5\sqrt3/6-1$, giving distance at least $\rho$. Rotation gives the same conclusion
for the other two leaves. Thus four distinct red points would have to use just
three blue vertices for every displacement bound below $\rho$.

## Return to the original grids

The red lattice has horizontal period one, and the blue lattice has horizontal
period $\sqrt3$. The differences $k-\ell\sqrt3$, $k,\ell\in\mathbb Z$, are dense
in $\mathbb R$. For an elementary proof, $(2-\sqrt3)^m$ belongs to this additive
group and tends to zero, so its integer multiples approximate any real number.

Suppose a matching of the original grids had displacement at most $C<\rho$.
Translate the matching horizontally by an integer $k$. Its source is still
$H$, while its target is $K+(k-\ell\sqrt3,0)$. Choose $k,\ell$ so that
$|1/\sqrt3-(k-\ell\sqrt3)|<\rho-C$. Moving every target by that remaining
horizontal difference produces a matching to $K+t$ at strict distance below
$\rho$, contradicting the four-point obstruction.

## An exact 31-point certificate

In red lattice coordinates $(m,n)$, take the origin and the $120^\circ$ rotation
orbits of the ten points
$$
 (-5,0),(-4,0),(-4,1),(-3,-1),(-3,1),
 (-2,-1),(-2,0),(-2,1),(-1,-1),(-1,1).
$$
The rotation acts as $(m,n)\mapsto(-m-n,m)$. Set $D^2=(88-50\sqrt3)/3$. Exactly
30 points of $K+t$ have distance strictly less than $D$ from this 31-point set,
and six more have distance exactly $D$. Thus every matching has supremum
displacement at least $D$ by the same translation argument.

The standalone [certificate verifier](lower_certificate.py) enumerates these blue
neighbors directly. Every red point satisfies $|x|\le7.5$ and $|y|<5$.
For $|a|\ge21$ the horizontal coordinate of a blue point has absolute value
greater than 14. For $|a|\le20$ and $|b|\ge21$ its vertical coordinate has
absolute value at least 11. Because $D<1$, checking $-20\le a,b\le20$ exhausts
all possible neighbors. Every squared distance belongs to $\mathbb Q(\sqrt3)$,
so the comparison uses integer arithmetic. Run `python3 lower_certificate.py`
from this directory.

These obstructions leave an interval between the lower bound and the proved
$1/\sqrt2$ upper bound. Pfoertner reported unmatched points in one numerical
finite-region matching at cutoff $0.7070$. The two finite obstructions here
count neighbors in the entire infinite blue grid. [Pfoertner’s November 2023 notes](https://www.randomwalk.de/sequences/MinimumDistance.pdf)
