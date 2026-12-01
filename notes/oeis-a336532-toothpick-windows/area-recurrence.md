# Area added at an arbitrary stage

Let $B(n)$ be the number of unit cells in the first quadrant first enclosed at stage $n$, including cells next to either axis. Reflection shows that $4B(n)$ is the area first enclosed in the whole plane at stage $n$. By the definitions in the OEIS entries this gives $4B(n)=\mathrm{A159796}(n)$ for $n\ge1$. Summing $4B$ gives the enclosed area A159786. Both entries were introduced by Omar E. Pol in 2009. [Area differences](https://oeis.org/A159796) · [Cumulative area](https://oeis.org/A159786)

The birth-time decomposition in the [window proof](proof.md) gives an exact recurrence. Its initial values are $B(0)=B(1)=B(2)=0$ and $B(3)=1$. For $M=2^k$ with $k\ge2$,

$$
B(M)=\frac{(k-1)M}{4},\qquad
B(M+j)=2B(j)+B(j+1)+\frac{M}{2}\mathbf1_{j=M-1}
\quad(1\le j<M).
$$

To see the second formula, put $L=M/2$ in the piece decomposition of $Q_{2L}$. At time $M+j$ the two unturned copies B and D contribute $B(j)$ each. The quarter-turned copy C contributes $B(j+1)$. The horizontal strip has $L$ cells, all first enclosed at $2M-1$. At time $2M$ the unturned copies contribute $2B(M)$, the turned copy is complete, and the vertical strip contributes $L$. Thus $B(2M)=2B(M)+M/2$. Together with $B(4)=1$ this gives the displayed dyadic value by induction.

For example, the whole-plane areas added at stages 13 through 16 are $4,28,72,48$. Their unequal individual values still yield equal total areas for the two colours at every dyadic stage. Indeed, for the signed sum $H(M)=\sum_{n=1}^M(-1)^nB(n)$ the old piece and the two unturned copies contribute $3H(M)$, and the turned copy contributes $-H(M)$. The two strips cancel. Hence $H(2M)=2H(M)$, and $H(4)=0$ implies $H(2^k)=0$ for every $k\ge2$.

## A discrepancy at stage 31

The generating rule gives cumulative areas of 608, 832, and 960 at stages 30, 31, and 32. The current A159786 table gives 864 at stage 31. This is the only disagreement among its 51 displayed terms. The two adjacent first differences in A159796 should consequently be 224 and 128 at stages 31 and 32. The current table lists 256 and 96. [A159786 table](https://oeis.org/A159786/b159786.txt) · [A159796](https://oeis.org/A159796)

The finite calculation can be checked without the recurrence. Starting from the original vertical toothpick, add every toothpick at an exposed end. Trace each face of the resulting planar grid graph with the face on the left and compute its oriented area by the shoelace formula. The positive areas belong to bounded faces. The table gives their counts. Run `python3 face_census.py 30 31 32` to reproduce it. [Planar-face checker](face_census.py)

| Stage | Area 1 | Area 2 | Area 4 | Area 8 | Area 16 | Total area |
|---:|---:|---:|---:|---:|---:|---:|
| 30 | 152 | 156 | 28 | 4 | 0 | 608 |
| 31 | 168 | 196 | 44 | 8 | 2 | 832 |
| 32 | 168 | 212 | 52 | 12 | 4 | 960 |
