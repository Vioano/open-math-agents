# Local rectangle/heart equivalence in the upper sector

Use the unit-cell coordinates and clockwise orientations of Nathaniel Johnston's `count_shapes.c` (seed at the origin, orientation 0). Let `B(z)` mean that the ordinary toothpick centered at `z` has appeared by stage n. Ordinary toothpicks have length two. Centers with even coordinate sum hold vertical toothpicks and odd-sum centers hold horizontal toothpicks. This follows immediately by induction on births. Consequently a unit horizontal edge is occupied exactly when its odd-sum endpoint is an occupied center. A unit vertical edge is occupied exactly when its even-sum endpoint is an occupied center.

Assume the upper-sector correspondence: at generation n+2 each Q cell `(x,y)` in the candidate stencil is occupied iff `B(F(x,y))`, where `F` maps into ordinary centers. Add the following table vector to `(floor(x/2),floor(y/2))`, indexing rows and columns by x mod 4 and y mod 4 respectively.

```
 (1,-1) (1, 1) (0, 0) (0, 0)
 (1,-1) (1, 1) (2, 0) (2, 0)
 (0, 0) (0, 0) (1,-1) (1, 1)
 (2, 0) (2, 0) (1,-1) (1, 1)
```

For each of the sixteen classes the images under F of the two endpoint-neighbor pairs have cardinalities one and two. The XOR of the two coincident images vanishes; the other pair consists of the two possible ordinary parents of F(x,y). Thus the upper-sector transition agrees exactly with ordinary growth wherever the chart applies to all participating cells. The local check explicitly verifies these finite identities, including which parent direction applies.

An occupied Q cell's orientation is fixed by the parities: `00→0, 10→1, 11→2, 01→3`. This follows from the eight endpoint incidence tests. An upward heart based at `(0,0)` requires occupied cells `(0,0),(-1,1),(-1,2),(0,2),(1,2),(2,2),(2,1),(1,0)` and empty cells `(0,1),(1,1)`. Rotate to get the other orientations.

For anchor `(x,y)` of orientation k, the doubled center of the candidate ordinary rectangle is `(x,y)+D[k]`, where `D=[(2,1),(0,0),(1,-2),(3,-1)]`. Even k gives a 2×1 rectangle, odd k a 1×2 rectangle. Let W be the five distinct ordinary centers supplying the six perimeter unit edges; let I be the unique center supplying the internal unit edge. The rectangle is a bounded 2-cell face iff all W are occupied and I is absent: the boundary closes and the only possible positive-length internal subdivision is the shared unit edge. Every positive-area face of area two has this form in the ordinary toothpick configuration by Applegate–Pol–Sloane's rectangle result, or equivalently use the source's direct request to count rectangles themselves.

Let P and N be the F-images respectively of the eight occupied and two empty Q stencil cells. Testing all sixteen residue classes of the Q anchor is exact because F advances by 2 ordinary grid units under a Q translation by 4. In eight classes P intersects N. In the other eight, P = W ∪ {E} and N = {I}. Here the following gives E, C, I at the stated representative:

| x mod 4 | y mod 4 | E | C | I |
|---|---|---|---|---|
|0|0|(1,-1)|(1,0)|(1,1)|
|0|3|(0,1)|(1,1)|(2,1)|
|1|1|(1,1)|(1,0)|(1,-1)|
|1|2|(2,1)|(1,1)|(0,1)|
|2|1|(1,0)|(2,0)|(3,0)|
|2|2|(2,0)|(2,1)|(2,2)|
|3|0|(3,0)|(2,0)|(1,0)|
|3|3|(2,2)|(2,1)|(2,0)|

In each row C belongs to W and its two possible parents are precisely E and I, by the orientation rule. Except at the ordinary initial seed, the presence of C requires at least one parent. Thus when W are occupied and I absent, E is present. Conversely the heart already requires W occupied and I absent. Exactly one good Q anchor corresponds to each potential ordinary rectangle: check `(X,Y) mod 4` of the doubled ordinary center, with one odd coordinate. Each class admits two possible orientations differing by 2; exactly one has disjoint P and N. The check and every set equality above are reproduced by `check_local.py`, which only reads finite stencils and does not use simulation.

The case C=(0,0) can occur only for two fixed Q anchors, (-2,1) and (-1,0), doubled rectangle centers (1,0) and (-1,0). Both lie in the initial diagonal neighborhood. At ordinary stage three the corresponding two rectangles, adjoining the initial vertical toothpick, first exist and remain thereafter: perimeter support centers are already born, and the absent horizontal centers (±1,0) never appear because their two vertical parents (±1,-1) and (±1,1) arrived simultaneously in stage three. At Q stage five the initial two hearts actually born have anchors (1,-1),k=2 and (-1,0),k=1. The nominal upper-sector anchor (-2,1),k=3 is not the representative of its mirror across the diagonal. These two initial ordinary rectangles are dealt with via whatever full-sector assignment is used. For the upper-sector rectangle with doubled center (-1,0), direct permanence of both initially empty Q cells can also be verified from the local Q rule (see the boundary argument). This lemma uses the assumed F correspondence only where all stencil cells are in its valid domain. It makes no cross-boundary assertion.
