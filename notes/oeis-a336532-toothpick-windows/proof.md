# The two colours of the toothpick window

Omar E. Pol's two conjectures in OEIS A336532 concern the standard toothpick process. A unit cell is coloured 1 if it is first enclosed at an odd stage, and 2 if first enclosed at an even stage. A monochromatic region connects cells across a shared side. After stage $2^k$, the two colours have equal area. For $k\ge 2$, colour 1 has one component and colour 2 has two.

The argument uses the uncoloured corner construction of [Applegate, Pol and Sloane, The Toothpick Sequence and Other Sequences from Cellular Automata](https://arxiv.org/abs/1004.3036), Theorems 1, 2 and 4 and the spatial decomposition preceding (6). For the conjectures and figures see [OEIS A336532](https://oeis.org/A336532) and for the proposed formal statement see [Left to Solve PR 136013](https://github.com/lefttosolve2/open-math-agents/pull/136013).

## Track the first enclosure of each cell

Use integer coordinates in which a toothpick has length two. Start with its midpoint at the origin and its direction vertical. Identify a cell with the coordinates of its lower left corner. Denote its first enclosure stage by $b(x,y)$. Reflection in either coordinate axis preserves the entire history.

Theorem 4 says every bounded face of the wall graph is a rectangle. Once closed, such a face is permanent. A new toothpick can enter only from an exposed endpoint. At an interior point of a straight boundary, any endpoint is already met by another boundary segment. At a corner the two sides also meet. There can be no new interior seed. Consequently a final face first encloses its cells exactly when its last boundary edge appears. Half of a face cut by a reflection axis has the same closure time, the other half having the reflected edge history.

For each power of two $L\ge 2$, Theorem 2 gives the rectangular window at stage $2L$. In the first quadrant its cells form
$$
Q_L=\{0,\ldots,L-2\}\times\{0,\ldots,L-1\}.
$$
Vertical sides of the full window are at $x=\pm (L-1)$, horizontal sides at $y=\pm  L$. A horizontal half-toothpick extends from each corner, and there are no exposed endpoints inside. At stage 4 the quadrant consists of $(0,0)$, born at 3, and $(0,1)$, born at 4.

## The corner and the two axis strips

For $0\le u<L-1, 0\le v<L$, the four embeddings below account for all but two length-$L$ strips of $Q_{2L}$.

| Piece | Cell in $Q_{2L}$ | First enclosure stage |
| --- | --- | --- |
| A | $(u,v)$ | $b(u,v)$ |
| B | $(L-1-u,L+v)$ | $2L+b(u,v)$ |
| D | $(L+u,L+v)$ | $2L+b(u,v)$ |
| C | $(L-1+v,L-1-u)$ | $2L-1+b(u,v)$ |
| S | $(L-1+t,0)$, $0\le t<L$ | $4L-1$ |
| W | $(0,L+t)$, $0\le t<L$ | $4L$ |

Here are the details for reading the table from the corner construction. At stage $2L$ the northeast half-toothpick is the segment from $(L-1,L)$ to $(L,L)$. At the next stage a vertical toothpick is centred at $(L,L)$. In the two sectors above the horizontal line $y=L$, the edge histories are the upper left and upper right ordinary quadrant histories of this new vertical seed. In the southeast sector the edge history is the ordinary quadrant history turned through a quarter turn, starting with the horizontal toothpick one stage earlier. These are the sectors that yield (6) in Applegate–Pol–Sloane. The next paragraphs justify the edge histories at their interfaces. With the sides measured in half-toothpicks, the top sectors are reflected about $x=L$, and the turned sector has axes $x=L-1, y=L$. These axes give the entries B, D and C of the table. Their interior wall segments, including their dates, are the translated interior segments of the corresponding quadrants.

We track the axis geometry as well as enclosure times. Keep, as part of the induction, the faces along the coordinate axes. For each $r=1,2,\ldots,L/2$ a power of two, the face on the positive horizontal axis occupies the cells
$$
 [r-1,2r-2]\times[-1,0]
$$
and closes at $4r-1$. The face on the positive vertical axis occupies
$$
 [-1,0]\times[r,2r-1]
$$
and closes at $4r$. The stage-4 base gives both for $r=1$. For $r=1$ the central vertical starting toothpick separates the horizontal face from its reflected partner on the negative axis. The indicated half-faces in a quadrant each have thickness one. Their real sides away from the axis determine the listed times by reflection.

The segment construction also requires checking that an endpoint on a seam never starts an extra toothpick. This can be checked inductively using the same axis rectangles. Apart from the initial vertical toothpick and the two horizontal toothpicks centred on its tips, the ordinary quadrant meets its horizontal axis only at the points $(2r-1,0)$, first at time $4r-1$, and its vertical axis only at $(0,2r)$, first at time $4r$. On the horizontal axis, these points are the ends of the two-cell-thick rectangles just described. A point strictly inside one of their axis intervals cannot acquire a toothpick, since it belongs to the interior of the final single face. Reflection forces any non-initial contact to consist of two opposing endpoints, so such a contact joins the two half-edges at its first appearance. The same reasoning applies to the vertical axis. The actual times of the end caps are part of the inductive construction below.

Translate the northeast corner to the origin by subtracting $(L-1,L)$. On lattice *points* the three copies send $(x,y)$ to $(1-x,y)$, $(1+x,y)$ and $(y,-x)$, respectively. The cell formulas in the table account for the lower left corner under reflection. At local stage 1 the first vertical toothpick is centred at $(1,0)$. At local stage 2 the two horizontal toothpicks are centred at $(1,1)$ and $(1,-1)$. These initialize the two upper ordinary quadrants and the turned quadrant one stage ahead. On the B–D seam the two reflected endpoints arrive together. Along the C–D seam D first touches the local point $(2r,0)$ from the ordinary horizontal-axis point $(2r-1,0)$ at time $4r-1$. C first touches the same point from the ordinary vertical-axis point $(0,2r)$ at time $4r$, one stage ahead. Thus both endpoints meet in exactly the same update. The B and C boundaries facing A meet the old solid sides of A; contact there always blocks further growth. The unit segment between the two local axis origins is the initial stub. Every potential new endpoint is now accounted for: in a sector interior the rigid motion preserves incidence and perpendicularity, and on a seam it is either paired with the opposing endpoint, or absorbed by the old wall or stub. Applying the exposed-end rule one stage at a time proves the claimed wall histories through local stage $2L-1$. At local stage $2L$ the exposed vertical ends on the outer edge receive the final horizontal toothpicks, as in Theorem 2. Throughout these local stages only the old end caps $r\le L/2$ are needed for the internal C–D seam; the new end caps at $r=L$ belong to the two outer strips.

First consider seams between pieces. Along the common vertical side of B and D the two copies are reflections, including their dates. Along the horizontal side of C and D the halves crossing the seam pair as follows. In D write a bottom-row cell as $(L+t,L)$. Its axis interval has $r-1\le t\le 2r-2$. In C the cell opposite it is the image of $(0,t+1)$. Its axis interval is $r\le t+1\le 2r-1$, giving exactly the same projection. The last real side in D appears at $2L+(4r-1)$ and the last real side in C at $2L-1+4r$. Thus both halves of the rectangle close together. When a copied axis half-face abuts an old solid side of A, the side is already present at stage $2L$. Its other three sides have the same dates as in the quadrant copy. At the first cell under B the horizontal initial stub is the separating side. Its date is $2L$ also. These checks include the central junction of B, C, and D. For a face wholly inside one copied sector every side is supplied by that copy.

Second consider the two strips. Apply Theorem 1 to the northeast corner using the old seed $(L-1,L)\longrightarrow(L,L)$. After $2L-1$ local steps, at global stage $4L-1$, the bottom side of that corner contains the horizontal segment from $(L-1,1)$ to $(2L-1,1)$ and its protruding vertical half-toothpick reaches $(2L-1,0)$. Reflect across the horizontal axis and add the old side $x=L-1$. These walls close the rectangle $[L-1,2L-1]\times[-1,1]$. It was open through stage $4L-2$ because any new edge in this sector descends from a seed tip at $(L,L)$ or $(L,-L)$. Only $L-1$ vertical generations have elapsed, and each can change the vertical coordinate by at most one. The line $y=1/2$ therefore leads out along the right-hand strip to infinity. The symmetric construction from the west cannot reach this passage. The closing generation adds the end cap, leaving the inside empty.

For the northern strip, at stage $4L-1$ the two corner rectangles provide the long sides $x=\pm1$ from $y=L$ through $y=2L$. Their inner end is the old edge at $y=L$. Through that stage only $L-1$ horizontal generations have elapsed, so the line $x=1/2$ in the upper strip still leads to infinity. At stage $4L$ the exposed vertical ends are joined by horizontal toothpicks, including the cap across $y=2L$. The result is the single face $[-1,1]\times[L,2L]$. This gives both new full axis rectangles and proves the induction assertion for $r=L$. The six pieces in the table partition $Q_{2L}$.

## Count the colours and connect the pieces

Label colour 1 by one and colour 2 by zero. The offsets in A, B and D preserve colours. C interchanges them. Strip S is all ones and W is all zeros. Since $Q_2$ has one of each colour, every $Q_L$ has exactly $L(L-1)/2$ of each.

We prove at the same time that each colour is connected within $Q_L$. Its bottom row consists entirely of ones, and its top row consists entirely of zeros. Its left column is one followed by zeros, and its right column is ones followed by a zero, reading upwards. These four boundary statements hold for $L=2$. Reading the table along its four outside edges gives the same statements for $2L$.

For completeness, the following pairs of side-adjacent cells exhibit enough joins to connect every piece of each colour. Coordinates are the locations of the two cells in $Q_{2L}$.

| Colour | Pieces | Adjacent cells |
| --- | --- | --- |
| 1 | A–S | $(L-2,0),(L-1,0)$ |
| 1 | S–C | $(2L-2,0),(2L-2,1)$ |
| 1 | C–D | $(L,L-1),(L,L)$ |
| 1 | D–B | $(L,L),(L-1,L)$ |
| 2 | A–W | $(0,L-1),(0,L)$ |
| 2 | W–B | $(0,2L-1),(1,2L-1)$ |
| 2 | A–C | $(L-2,L-1),(L-1,L-1)$ |
| 2 | B–D | $(L-1,L+1),(L,L+1)$ |

Every entry follows from the preceding boundary statements, including $L=2$. By induction each colour in each copy is connected. Each of the two lists of joins is a tree on the pieces carrying that colour. This proves quadrant connectivity.

Reflect $Q_L$ across the two axes. The ones meet across the horizontal axis along the entire bottom row, and meet across the vertical axis in its bottom cell. Thus all ones in the full window are connected. The zeros meet across the vertical axis above the bottom cell and at its reflected points below. The entire two rows straddling the horizontal axis consist of ones, so the upper and lower zero components are disjoint. Four copies also give exactly $2L(L-1)$ cells of each colour in the full window. For the first two dyadic stages, 1 and 2, no cells are enclosed and both counts vanish. This proves both assertions.
