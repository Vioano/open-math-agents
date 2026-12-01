# A short proof of the folded-network inequality

Let $G$ be a finite list of straight segments. Repeated entries count separately. Suppose the graph of endpoints is connected. A test line colours points in its open positive half-plane black and all other points white. Write $c_T(G)$ for the number of edges whose endpoints have different colours. The following bound holds for either orientation of every line. Consequently it also bounds the number of old edges that a fold strictly crosses.

Split every edge at the fold axis $H$ if its endpoints lie on opposite sides. Let $A$ contain the pieces on the positive side and $B$ the pieces on the negative side. Assign edges lying on $H$ to $A$. Let $r$ denote reflection about $H$. Form two lists of edges, preserving multiplicities,

$$
G_+=A\sqcup r(B),\qquad G_-=r(A)\sqcup B.
$$

**The two colours give an exact conservation law.** Subdivision at any point of a straight segment leaves its number of endpoint colour changes fixed. If the old endpoints have the same colour, the whole segment has that colour by convexity. If their colours differ, precisely one of the two new edges changes colour. This remains true at a vertex on the test line. Reflection changes a test $T$ into the reflected test $r(T)$, carrying the designated open half-plane with it. Hence

$$
c_T(G_+)+c_T(G_-)=c_T(G)+c_{r(T)}(G).
$$

**The opposite folded graph pays for the new edge.** Let $a,b$ be the extreme axis vertices in the subdivided graph, ordered along $H$. Both folded graphs contain $a,b$ as vertices, since reflection fixes $H$. Both graphs are connected because subdivision preserves paths and each fold maps paths edge by edge. If $a,b$ have different colours there is a change of colour on every path between them in $G_-$. It follows that

$$
c_T(G_+\sqcup\{[a,b]\})
\le c_T(G_+)+c_T(G_-)
\le 2\max_U c_U(G).
$$

When there is one axis vertex we take $a=b$. When there are none we can add a point at any vertex of $G_+$, which contributes zero and preserves connectedness. An edge lying on $H$ occurs once in each folded network in the conservation law. The interval $[a,b]$ contains every old point on $H$. On each cut piece, either one endpoint is the unique axis point or the entire piece is on $H$ and both its endpoints are in the interval.

An auxiliary boundary edge may be subdivided initially to attach an internal crease carrier at an endpoint. The conservation of colour changes under subdivision preserves the initial bound. The initial carrier for each true history stays a single indexed network edge. Subsequent cuts retain that indexing through the two lists. The supplement can fill a gap joining disconnected pieces of the physical paper.

The core equality and inequality are in [Piercing.lean](Piercing.lean). [Clip.lean](Clip.lean) constructs the cuts for the folding rule of the proposed statement. [NetworkPaths.lean](NetworkPaths.lean) verifies connectedness. [Extreme.lean](Extreme.lean) selects the extreme axis vertices. [NetworkAdvance.lean](NetworkAdvance.lean) puts these results together in `Clip.exists_next`. The published [full argument](proof.md) gives the maximum counting formula and the matching construction.
