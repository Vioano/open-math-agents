# A correspondence between toothpick rectangles and Q-toothpick hearts

Omar E. Pol asked whether the number of rectangular faces of area two at generation
$n$ in the ordinary length-two toothpick process equals the number of hearts at
generation $n+2$ in the Q-toothpick process. The answer is yes for every $n\ge1$.
At $n=3$, each process has two of the indicated shapes; at $n=8$, each has twelve.
[Pol’s 2012 question](https://njohnston.ca/2011/03/the-q-toothpick-cellular-automaton/#comment-4025)
· [A211008](https://oeis.org/A211008) · [A188346](https://oeis.org/A188346)

The proof gives a bijection at each generation. It uses an exact birth-time formula
in the ordinary process, a change of coordinates for the quarter-circle cells,
and finite local checks on their common boundary. The finite checks below verify
identities for residue classes and intervals of constant occupancy. No empirical
cutoff in the generation number occurs in the argument.

## Two birth clocks

Use centers in $\mathbb Z^2$ for ordinary toothpicks, with one vertical toothpick
at the origin at stage one. An even coordinate sum permits a vertical toothpick
and an odd sum permits a horizontal one. A new toothpick grows at a sole exposed
end. An unoccupied even site can consequently be born from exactly one of its two
horizontal neighbors; at an odd site the parents are the two vertical neighbors.
Let $B$ be the first generation in which a center is occupied, or infinity if
it never is.

For Q-toothpicks, label the square containing each quarter-circle arc by its
lower left corner $(x,y)$, using Johnston’s integer coordinates and orientations
$0,1,2,3$. His first arc occupies $(0,0)$ in orientation zero. It joins $(0,1)$
to $(1,0)$ and is centered at $(0,0)$. At a singly occupied tip two new arcs
continue the tangent. A candidate arc can therefore enter from either of its two
ends. In each case exactly one of two possible incident parent arcs must already
be present. Parity fixes the orientation of the arc in any occupied square.
The four orientation cases, the two incidence pairs and reflection in $x=y$ are
checked in [the growth certificate](dynamics.py).
[Johnston’s original rule and shape-counting program](https://njohnston.ca/2011/03/the-q-toothpick-cellular-automaton/)

Pol had already noted an equality of total counts for a Q construction with a different starting configuration. Here we use the single-arc initial condition in A187210 and compare individual faces and hearts. [Earlier observation in A139250](https://oeis.org/A139250)

The map $F$ associates each Q square on the upper side of the diagonal to
an ordinary center. Away from the diagonal each ordinary toothpick produces a
group of four Q squares with a two-stage delay. For a vertical toothpick at
$(u,v)$ the offsets of its four squares from $(2u,2v)$ are
$(-2,-1),(-1,-1),(-2,2),(-1,2)$.
For a horizontal one they are $(-3,0),(-3,1),(0,0),(0,1)$.
These groups partition the integer grid when continued across the plane.
The inverse table is in [the local correspondence](local-bridge.md).
In the Q incidence test, the two parents at one end of a square project to a
single center and cancel. The other end projects to the two ordinary parents.
This works in all sixteen coordinate residue classes. A small correction on the
diagonal accounts for the single initial arc and interaction across the diagonal.

## A diagonal translation lemma for the ordinary clock

For any positive dyadic $P\ge 2$ and nonnegative integers $a,b$ with
$|a-b|<P$,
$$
 B(a+P,b+P)=2P+B(a,b),
$$
where an infinite time stays infinite. We use $P=16$.

We recall the precise ordinary clock identities used here. It is invariant
under either coordinate reflection. In the quarter window of width $2L$, with
$L\ge2$ dyadic and $0\le x<2L,\ 0\le y\le 2L$, the old subwindow
$x<L,\ y\le L$ keeps its dates. At $y\ge L$ outside the old subwindow, for
$x>0$, the new date is $2L+B(|x-L|,y-L)$. At $x\ge L,\ 0<y<L$ it is
$2L-1+B(L-y,x-L+1)$. The top edge has
$B(x,L)=2L$ for odd $x<L$ and infinity for even $x<L$. On the axes only the
origin (time 1) and $(0,\pm1)$ (time 2) occur. The base window is given by
$B(0,0)=1,B(0,1)=2,B(1,1)=3,B(1,2)=4$ with its remaining centers absent.
These identities follow from the corner decomposition of the ordinary automaton.
The Lean lemmas named `clock_correct`, `birth_in_window`, and `clock_top`
verify the recurrence for the actual growth rule. [Public checked source](https://github.com/Vioano/open-math-agents/blob/7abb2850e70a1ca01fba333397380e9b09e46f6c/notes/oeis-a336532-toothpick-windows/proof.md)
· [Source of the complete Lean proof and verification receipt](https://github.com/lefttosolve2/open-math-agents/pull/136013#issuecomment-7326813489)

Write the coordinates in blocks of $P$. If both belong to block $k$, write
$a=kP+i, b=kP+j$ with $0\le i,j<P$. Every common leading binary one of
the block indices subtracts the same dyadic $L\ge P$ from both coordinates and
adds $2L$ to the clock: when the bit is their leading bit, both coordinates
belong to $[L,2L)$, so the upper rule applies. Consequently
$B(a,b)=2kP+B(i,j)$. The same identity holds in block $k+1$.

The remaining case consists of neighboring blocks. Remove their common leading bits in the same way.
The first differing bit puts their intervening block boundary at a power of two
$L\ge P$. If the smaller coordinate is the first one, the coordinates are now
$(L-s,L+t)$, $1\le s<P$ and $0\le t<P$. For $t>0$ the additional clock
is $2L+B(s,t)$. For $t=0$ the top-edge rule gives $2L$ if $s$ is odd and
infinity otherwise. If the smaller coordinate is the second, they are
$(L+s,L-t)$, $0\le s<P$ and $1\le t<P$, and the additional clock is
$2L-1+B(t,s+1)$. Strict distance less than $P$ ensures both smaller coordinates
stay positive in these crossings. Adding back the stripped bits replaces the
$2L$ in each formula by twice the original block-boundary coordinate. Translating
by $(P,P)$ increases that boundary by $P$ and preserves $s,t$ and their parity.
This proves the lemma in all cases.

## The Q clock, including the seam

Define $Q(x,y)$ on the upper side by $2+B(F(x,y))$, with the six explicitly
listed boundary cases in [the growth proof](dynamics.md). On the lower side use
$Q(x,y)=Q(y,x)$. In particular the even diagonal cells are absent, except
for the initial arc. To prove the proposed clock equals the actual clock, assign
to each pair of parent times the first generation in which it can produce a
candidate. For unequal times this is one plus the smaller, for equal times it is
infinity. Take the earlier of the two ends. An unseeded square’s birth time must
obey this equation. Conversely a positive-time clock with precisely the stage-one
seed that obeys these equations reproduces every stage by induction.

For $y-x\ge5$ the residue-class cancellation above gives the equation directly.
At $0\le y-x\le4$ every square and both endpoints of each incidence pair
involve only ordinary centers satisfying $|a-b|<16$. Outside a central interval,
simultaneous translation of $(x,y)$ by $(32,32)$ away from the origin therefore
adds 32 to all finite times and preserves all infinite times. Reflection gives
the corresponding negative-tail assertion. The explicit boundary values obey
the same translations. The two-port operation commutes with adding 32. Checking
$-48\le x<48$ on those five rows proves all the remaining equations, including
the sites on the reflection line. [Exact 480-equation verification](dynamics.py)

**Agreement with the physical exposed-end rule.** Every arc has an even-even
circle center. Given a center $O$ and an endpoint $v$, the two smooth
continuations are centered at $O$ and $2v-O$, so this property follows by
induction from the seed. Each unit square therefore permits only one orientation.
Each tip of a possible arc
can touch four parity-compatible arcs: the candidate, its sibling on the same
side of the tangent, and the two parents from the opposite side. For the
orientation-zero candidate the sibling offsets are $(0,1)$ at its upper-left
tip and $(1,0)$ at its lower-right tip. The other orientations rotate this
configuration. A discrepancy at a still-empty candidate would need an occupied
sibling and exactly one occupied parent. Off the seam, either the two parents
have the same $F$-image, or the sibling has the candidate's $F$-image and cannot
appear before it. On the seam let $a\le b$ be the two parent times and $s,c$
the sibling and candidate times. The inequality $\max(a,s)\ge\min(b,c)$
excludes any discrepancy at any stage. Checking both endpoints on the same
480 representatives suffices by the diagonal translation lemma. Reflection also
exchanges the siblings. Thus the two-port update grows precisely from physically
exposed ends in the seeded automaton. [Physical endpoint check](exposed.py)

## The bijection

An ordinary $1\times2$ or $2\times1$ rectangle is a face at time $n$ exactly
when its six unit perimeter edges are present and its one interior edge is
absent. Five ordinary toothpick centers supply the six perimeter edges. In the
Q process a heart is bounded by eight arcs, with two empty interior squares in
Johnston’s four rotated templates. [Local stencil and argument](local-bridge.md)

Use a doubled ordinary face center $(X,Y)$. Its coordinates have opposite parity.
A Q heart anchored at $(x,y)$ with orientation $o$ maps to
$(X,Y)=(x,y)+D_o$, where
$$
  D_0=(2,1),\quad D_1=(0,0),\quad D_2=(1,-2),\quad D_3=(3,-1).
$$
Only hearts whose geometric centers satisfy horizontal coordinate less than
vertical coordinate are used in this upper-side map. The geometric center of a
heart is the center of its bounding box; its displacement from the anchor is
$(1/2,1),(-1,1/2),(-1/2,-1),(1,-1/2)$ in orientations $0,1,2,3$.
Thus no heart center lies on the reflection line and no ordinary face center lies
on it either.

For $Y-X\ge17$, the two possible Q anchors for $(X,Y)$ and their full
templates lie on the upper side with every cell at least three units above
the diagonal. Their clocks there are given by $2+B\circ F$. In the eight bad
residue classes a candidate asks for the very same ordinary center to be present
and absent. In each of the other eight, the template asks for the five
perimeter supports, absence of the internal support, and one extra center $E$.
One perimeter support has parents $E$ and the absent internal support, so $E$
must already be present. That perimeter support cannot be the seed in this
range. For each possible face center exactly one of its two anchors is in a
good class. This proves the claimed one-to-one match. For $Y-X\le-17$ neither
candidate heart is on the upper side.

For $|Y-X|\le15$ compare the two candidate templates using the actual $Q$
clock, retaining only geometric heart centers on the upper side. Their combined
number must be the ordinary face indicator if $X<Y$, and zero otherwise.
The clocks involved change truth only at their finite birth times. The exact
check below takes the union of all such times (subtracting two for Q clocks)
and one test below their minimum. For each of the sixteen odd values of $Y-X$,
the ordinary centers used by the comparison have coordinate difference less
than 16. In the positive and negative tails all coordinates have common sign.
Translation outward by $(32,32)$ thus raises every finite time by 32 and
leaves the comparisons invariant over integer time. In particular it suffices
to check $-80\le X<80$: the positive tail can be reduced to $48\le X<80$
and the negative one to $-80\le X\le-49$. The program verifies the necessary
residue and sign bounds together with all 2,560 representative comparisons.
[Face correspondence at every change of occupancy](faces.py)

Reflection in $x=y$ pairs upper and lower Q hearts. Rotation by 180 degrees
pairs upper and lower ordinary faces and preserves the initial vertical toothpick.
Extend the upper-side bijection to the lower side by these two symmetries.
This proves the equality for every generation.

Run the four finite checks from this directory:

```sh
python3 check_local.py
python3 dynamics.py
python3 exposed.py
python3 faces.py
```
