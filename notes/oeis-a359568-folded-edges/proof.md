# The maximum number of folded edges of a square

For $n\ge 2$, the maximum number of folded edges after $n$ straight folds through the whole stack is

$$
a(n)=3\cdot2^{n-2}+n-2.
$$

Together with $a(0)=0$ and $a(1)=1$, this proves S. Brunner's conjecture $a(n)=2a(n-1)+4-n$ for $n>2$. The bounds apply to both counting conventions discussed in the proposed formal statement. The upper bound counts distinct pieces by their folding history, even when their final images coincide. The lower-bound construction gives distinct supporting lines in the X-ray view. [OEIS A359568](https://oeis.org/A359568) · [Brunner's clarification to the editor](https://oeis.org/A359568/a359568.txt) · [Proposed folding model](https://github.com/lefttosolve2/open-math-agents/pull/163043)

## An auxiliary network that also covers gaps in the paper

A network is a finite list of nondegenerate closed line segments in the plane. Segments retain their multiplicities. Its geometric union must be connected. An axis *crosses* a segment if its two endpoints lie strictly on opposite sides. Write $P(G)$ for the largest number of segments crossed by any straight line. A small perturbation of a testing line preserves all its strict crossings. Thus in computing $P(G)$ we can avoid any specified finite collection of points and directions.

To fold $G$ about a line $H$, cut every segment it crosses at its intersection with $H$. Reflect the pieces on the moving side. Keep a segment lying on $H$ once. If $H$ meets $G$, also insert the interval $I$ on $H$ between the two extreme points of $H\cap G$, provided this interval has positive length. This inserts the **whole interval**, including any possible gaps. Call the new network $G'$. Its geometric union is connected: the folded image of the old union is the continuous image of a connected set, and the endpoints of $I$ belong to it.

**Network lemma.** $P(G')\le 2P(G)$.

Fix a testing line $T$ attaining $P(G')$ in general position. We can require $T$ and its reflection $T'$ about $H$ to avoid the old vertices and all intersection points of $H$ with old supports different from $H$, and to be neither parallel nor perpendicular to $H$. These are finitely many exclusions. Let $z=T\cap H$. Let $R$ be the open half of $T$ on the kept side, starting at $z$, and $R'$ its reflection across $H$. Each crossing of a folded old piece away from $z$ comes from an intersection of the original segment with $R$ or $R'$, counted with multiplicity. The total number of old intersections with the two **whole** lines $T,T'$ is at most $2P(G)$.

If $I$ is absent or is not crossed by $T$, that bound already suffices. Suppose $T$ crosses $I$ and let $b$ be the number of old segments on $H$ whose interiors contain $z$. They give $b$ crossings in the folded old network but are counted $2b$ times by $T,T'$. For $b\ge1$ this pays for the one new crossing with $I$.

It remains to treat $b=0$. Now $z\notin G$. Because $z$ is in the interior of $I$, $G$ has points on both open half-lines of $H$ starting at $z$. The open rays opposite $R$ and $R'$ bound a sector with one of those half-lines in its interior and the other outside. A path in $G$ between the two points must cross the boundary of that sector. It cannot go through $z$ or an old vertex. A finite connected union of segments is path connected, so at least one old crossing of $T$ or $T'$ belongs to an opposite ray. The corresponding crossing contributes nothing to the folded old pieces. It pays for the crossing with $I$. This proves the lemma for the arbitrary fold axis $H$, including axes containing old segments.

## Starting after the first two folds

Enlarge the initial sheet temporarily to the whole plane. After one fold its image is a half-plane. Take coordinates in which the second fold keeps $y\ge0$. If the first folded half-plane was $ux+vy\le w$, the second image is described by

$$
y\ge0,\qquad ux-|v|y\le w.
$$

For nonparallel axes ($u\ne0$) this is a convex sector $K$. The first crease gives two possible rays on $ux\pm vy=w$, and the second crease lies on the bounding ray along $y=0$. Of the first two rays, one is the other boundary ray of $K$. The third ray lies inside $K$ or coincides with that boundary. This description bounds the images of the corresponding true crease labels from the square even if an axis missed part of the paper.

The actual twice-folded square is bounded. Truncate $K$ by a straight line sufficiently far away to obtain a closed triangle $D$ containing the entire actual stack. Take the three sides of $D$ and the truncated third ray as $G_0$. When two rays coincide, use separate segment entries. A generic test line crosses at most two sides of the triangle and at most once the additional segment. Hence $P(G_0)\le3$. The initial three possible positive-length histories have distinct entries of $G_0$ containing their images.

If the first two axes are parallel, the first crease stays a single line after the second operation. The second crease lies on the new supporting line of the stack. Choose a sufficiently large closed rectangle $D$ on the kept side having that line as one edge. Use its four boundary segments and the part of the other crease line in $D$ when it is needed; this network again has $P(G_0)\le3$. Coincident axes and missing creases are included in the same bound. In both starting cases the auxiliary network contains the entire boundary of $D$.

## Every true crease label has its own network segment

Start with the single closed polygonal region $D$. At each subsequent fold, intersect every current convex polygon with the two closed half-planes, carry the parts by their assigned isometries, and follow their images as a finite collection of convex polygons. Discard parts of empty interior. Every point in such a part lies on the fold axis and belongs to the other, nondegenerate polygonal part. Both fold maps agree on the axis. These polygon images cover every point of the true stack at every stage.

Inductively $G$ contains the boundary of every polygon in the collection. To see the induction step, the old boundary segments are split and carried by the fold. The remaining new boundary is on $H$. Each section of a convex polygon by $H$ is a closed interval or a point, and its endpoints are on the old boundary. Thus the entire section is covered by $I$, or by a point of the folded old network if the section consists of a single point. This also shows directly that every new crease lies inside $I$, even when the physical material on $H$ has several disconnected intervals.

Keep an injection from the positive-length history labels of the true paper to individual segment entries of $G$, with each label's entire current image contained in its assigned segment. It holds at $G_0$. When an old segment is cut, assign its positive and negative children to the corresponding folded pieces. A label with positive length cannot be mapped to one point, because the map from the original sheet after finitely many folds consists of finitely many isometries on the domains of their respective sign choices. Consequently for a support different from $H$ the on-axis child has zero length. A segment lying on $H$ can have only the on-axis child. If only one child has positive length it is assigned the appropriate carried segment. A newly created positive-length label is assigned the new segment $I$; positive length ensures that $I$ is nondegenerate. An old zero-length label produces only zero-length subsets. This preserves the injection, including multiplicities.

Let $b_k$ be the number of true positive-length labels after $k$ fixed folds. An old label can contribute two positive children only when its assigned segment is strictly crossed. This implication remains true for a label made of two widely separated parts: their **one containing segment** crosses $H$ in the intervening gap. Therefore, with $k\ge2$ and $G_{k-2}$ the current auxiliary network,

$$
b_{k+1}\le b_k+1+P(G_{k-2}),\qquad P(G_{k-2})\le 3\cdot 2^{k-2}.
$$

There are at most three true labels after two folds. Summing over $2\le k<n$ gives $b_n\le3\cdot2^{n-2}+n-2$. This bounds historical labels and hence the number of distinct visible support lines. Brunner's two initial folds followed by parallel folds attain the bound; an [explicit rational construction and distinctness proof](lower-bound.md) works at every depth.
