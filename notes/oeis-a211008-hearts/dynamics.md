# From the ordinary growth clock to the Q growth clock

An integer clock records the first generation at which a cell is present, and $\infty$ records perpetual absence. Reflection in $x=y$ fixes the initial quarter circle and exchanges its two endpoints. Johnston's two incidence tests are exchanged under $(x,y,o)\mapsto(y,x,-o\bmod4)$. This symmetry allows us to treat the closed half-plane $x\le y$. The cells on the diagonal still participate in both incidence tests. [Johnston's original Q-toothpick description](https://www.nathanieljohnston.com/2011/03/the-q-toothpick-cellular-automaton/)

For each lattice cell the only possible orientation is $o=(x\bmod2)\mathbin{\mathrm{xor}}(3(y\bmod2))$. For any other candidate orientation, all four putative parents have the wrong orientation at their own lattice points. For the stated orientation, both members of both pairs have the correct orientation. These assertions follow directly for the four parity classes from the incidence offsets listed in [dynamics.py](dynamics.py). The seed has the indicated orientation.

Suppose a port can receive two persistent parents, born at times $a,b$. If $a=b$, the port never sees exactly one parent. If $a\ne b$, it sees exactly one for the first time at $\min(a,b)$, so it can give a new cell at $1+\min(a,b)$. Call this function $D(a,b)$, with $D(a,a)=\infty$. The two ports act independently and a single successful port suffices, so the clock of an unseeded cell is the minimum of the two port clocks. These equations and the stage-one seed determine the entire deterministic evolution by induction on generation. In particular, they establish absence as well as presence.

Let $B$ be the ordinary toothpick centre birth clock, with its vertical seed at the origin. Let $F$ be the four-by-four offset map in [strip.py](strip.py). On the upper side, define a candidate by $2+B(F(x,y))$, leaving infinity unchanged. Use the following complete boundary values.

| Position | Candidate birth time |
|---|---|
| $(0,0)$ | $1$ |
| $(x,x)$ with nonzero even $x$ | $\infty$ |
| $(x,x)$ with odd $x<0$ | $2-x$ |
| $(x,x)$ with odd $x>0$ | $x+4$ |
| $y-x\in\{1,2\}$ and $x=-1$ | $2$ |
| $y-x\in\{1,2\}$ and $x\ge3$, $x\equiv3\pmod4$ | $x+7$ |

Use reflection $Q(x,y)=Q(y,x)$ on the lower side. The seed and the two exceptional cells at $x=-1$ give the initial branch of the arc. For example, a positive odd diagonal cell and a negative odd diagonal cell at equal distances from the origin have different birth times. The origin and the diagonal cells are part of the same update proof.

**Interior.** If $y-x\ge5$, all four potential parents have $y'-x'\ge3$, so none needs a boundary correction. At each of the sixteen residues $(x\bmod4,y\bmod4)$, the $F$-images of one pair are a double occurrence of the same ordinary centre. The $F$-images of the other pair are exactly the ordinary parents of $F(x,y)$. For even coordinate sum at the ordinary centre, its two parents are left and right. For odd sum they are above and below. Thus the first port cannot trigger, and the other passes precisely the ordinary birth equation with its constant two-generation delay. All preimages of the ordinary seed have $y-x\le4$ and are checked below.

**Boundary.** Take the five rows $0\le y-x\le4$ together, using the actual four parents even when one lies on the lower side. Their parents all satisfy $|y'-x'|\le6$. After reflecting a parent if necessary, its ordinary image under $F$ lies within distance 15 of the ordinary diagonal; the offset table verifies this bound directly.

The ordinary strip translation lemma with width 16 adds 32 to every finite birth time when both nonnegative coordinates move out by 16, leaving infinite times fixed. Hence translating a Q cell by $(32,32)$ in the positive tail, or by $(-32,-32)$ in the negative tail, adds 32 to every finite clock needed in its update. Indeed, both coordinates of each ordinary image already have the appropriate common sign, its residue pair is unchanged, and each coordinate moves outward by 16. The explicit boundary clocks in the table obey the same translation. The port function $D$ and the minimum of its two outputs commute with this common addition.

It therefore suffices to check the five rows at $-48\le x<48$. A positive-tail centre with $x\ge48$ reduces by multiples of 32 to $16\le x\le47$. A negative-tail centre with $x<-48$ reduces to $-48\le x\le-17$. Throughout these reductions all parent coordinates and their ordinary images retain the required signs. On these 480 representatives the candidate has just one seed and its other 479 clocks coincide with the two-port update values. [dynamics.py](dynamics.py) verifies these finite equalities using the ordinary dyadic recurrence. By induction on generation the candidate is the Q-toothpick clock at every lattice cell.
