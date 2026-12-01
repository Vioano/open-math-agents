# A rational folding construction for OEIS A359568

S. Brunner asks for the maximum number of distinct straight folded edges after a square is folded flat $n$ times. A single operation folds every overlapping layer on one side of its straight axis. For all $n\ge2$ the construction below gives at least

$$
3\cdot 2^{n-2}+n-2
$$

distinct supporting lines in the folded stack. This is the closed form predicted by Brunner's recurrence and initial values. Brunner already described the geometric strategy of using two initial folds followed by a family of parallel folds. The coordinates below make the construction explicit for arbitrary $n$ and separate every pair of resulting supporting lines. The matching upper bound for every folding strategy is proved in the [network argument](proof.md). [OEIS A359568](https://oeis.org/A359568) · [Author's clarifications](https://oeis.org/A359568/a359568.txt) · [Proposed formal statement](https://github.com/lefttosolve2/open-math-agents/pull/163043)

## The first two folds

Translate the open unit square so that its centre is the origin. First reflect $x<0$ across $x=0$. Next reflect $y<x$ across $y=x$. In the stack the first crease now has one segment on the ray $(0,t)$ and one on the ray $(-t,0)$. The second crease includes the segment $(t,t)$. All three contain the indicated points for every $0<t<1/2$. In particular each of their ranges under the linear functional $h(x,y)=-x+2y$ contains $(0,1/2)$.

## A single family of parallel folds

Let $m=n-2$. At step $j=1,\ldots,m$ use the axis $h=c_j$, where $c_j=1/(2\cdot3^j)$, and move the side $h>c_j$. Reflection changes the $h$-coordinate $t$ to $2c_j-t$ and leaves the coordinate along the axis unchanged. Write $c_0=1/2$.

Suppose a current descendant of one of the three initial segments has $h$-range containing $(0,c_{j-1})=(0,3c_j)$. The two open subsegments with $h$ respectively in $(0,c_j)$ and $(c_j,2c_j)$ both cover $(0,c_j)$ after the fold. Each has positive length and both figures belong to the actual sheet. Induction gives $2^m$ segments from each of the three original creases.

The fold at $h=c_j$ creates a positive-length crease. On the initial sheet a neighbourhood of the ray $(0,t)$, $t>0$ small, maps after the first two folds onto a half-neighbourhood with this ray on its edge. At every descendant the crossing lies strictly off the intervening fold axes, so their restricted transformations are isometries on a sufficiently small half-neighbourhood. The new axis crosses this half-neighbourhood transversely. It contains a genuine interval of previously uncreased material, apart from its finitely many intersections with earlier nonparallel supporting lines. Earlier parallel creases lie on different levels. At step $j+1$ the whole new crease moves to $h=2c_{j+1}-c_j=-c_{j+1}$, where it stays for every later step. Thus the $m$ later creases have distinct final levels.

## Distinctness in the X-ray interpretation

Use $s(x,y)=2x+y$ as coordinate along the parallel fold axes. Up to a common scale $(s,h)$ are orthogonal Euclidean coordinates. The three initial supporting lines have slopes $h/s$ respectively $2,-1/2,1/3$, all finite, nonzero and of distinct absolute values. Hence different initial lines remain distinct under any history of these reflections. No descendant is parallel to a new fold axis.

For an individual initial line, a word of reflection choices acts by $(s,h)\mapsto (s,\varepsilon h+b)$, where $\varepsilon$ is the product of the signs in that word. The translation has the form $b=2\sum_{j=1}^m d_jc_j$ with $d_j\in\{-1,0,1\}$. The coefficient $d_j$ is zero exactly when the $j$th reflection was skipped. Distinct words have different zero patterns. The finite balanced ternary sums are distinct: at the first differing digit, its contribution has magnitude at least $3^{-j}$; the absolute contribution of all later differences is at most $2\sum_{i=j+1}^m3^{-i}<3^{-j}$. Hence two words with the same slope have different intercepts. All $3\cdot2^m+m$ claimed supporting lines are distinct, including in a literal X-ray count.
