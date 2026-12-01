# A correction to the ball recurrence for the order-five cubic honeycomb

Let $B_n$ count the cubes within $n$ face crossings of one central cube in the regular hyperbolic honeycomb $\{4,3,5\}$. Its radius-17 ball contains **38,568,829,879** cubes. Substitution of the 17 preceding ball counts in Kopczyński's 2020 recurrence gives **38,568,829,639**. The right-hand side needs **+240 at every index**, beginning with $d=0$. Skirrow's 2025 generating function for the balls holds exactly. [OEIS A247308](https://oeis.org/A247308) · [shell counts A356835](https://oeis.org/A356835)

## Exact verification

Use $s_n=B_n-B_{n-1}$, with $B_{-1}=0$. Write $Q(t)$ for the 2020 recurrence polynomial, normalized by $Q(0)=1$. Its coefficients in increasing degree are

$$
(1,-3,-2,-7,-1,5,-3,2,18,-18,-2,3,-5,1,7,2,3,-1).
$$

The shell numerator $P(t)$ has coefficients

$$
(1,3,10,17,17,25,27,10,10,10,10,27,25,17,17,10,3,1).
$$

The regular geodesic tree structure of Celińska-Kopczyńska and Kopczyński has 3,175 states for this honeycomb. Section 2 identifies tree depth with cell-graph distance. Section 4.2 constructs one root for each auxiliary tile type. The five types arise when canonical orientations break symmetry, as explained in Section 3 and Appendix A. The underlying regular honeycomb is cell-transitive, so each choice of root gives the same geometric shell counts. The choices of *tree edges* may differ. Appendix B, Table 2 identifies this case and its initial values. The last paragraph of Section 4.2 explains why their simplification of the side-connection termination check preserves coordination counts. This argument uses their published geometric result. [Paper](https://arxiv.org/pdf/2208.13816) · [Data release, version 1](https://doi.org/10.6084/m9.figshare.20713306.v1)

Let $M_{ij}$ count child ports of state $i$ with state $j$. The sum $u_0$ of the five root unit rows evolves as $u_n=u_0M^n$. Direct integer arithmetic gives

$$
\sum_{j=0}^{17} Q_j u_{18-j}=0
$$

in all 3,175 coordinates. Multiplication by $M$ proves the corresponding identity for each $n\ge18$. The first 18 scalar convolution coefficients, divided by five, give exactly $P$. Therefore $Q(t)\sum s_n t^n=P(t)$.

There is also an independent all-depth arithmetic check for **each root separately**, without appealing to equality of counts across roots. Take the column $W=\sum_{j=0}^{17}Q_j M^{18-j}\mathbf{1}$. For every one of the five roots $r$, the verifier checks $(M^kW)_r=0$ for each $0\le k<3175$. Cayley–Hamilton applies to the integer matrix $M$ of size 3,175 and gives zero for every later $k$. The program also verifies all 18 initial convolution coefficients at each individual root.

The ball generating function is $P(t)/[(1-t)Q(t)]$. The two factorizations in Skirrow's display are checked by polynomial multiplication in the verifier. Since $\deg P=17$, the coefficient of $t^n$ in $P(t)/(1-t)$ equals $P(1)=240$ for every $n\ge17$. Thus the published ball recurrence has constant error 240, including throughout the reported experimental range.

## Prior observation and platform record

In OEIS revision **#39, April 29, 2025**, Skirrow had already observed that the order-17 recurrence appeared to describe forward differences and supplied the order-18 polynomial for the ball counts. Later OEIS editors explicitly asked whether the generating function had been proved and retained the conjecture designation. The earlier observation and polynomial belong to Skirrow. The verification here supplies the all-depth integer arguments for that generating function and the corresponding numerical discrepancy. [Revision #39](https://oeis.org/history?seq=A247308&start=10) · [subsequent editorial discussion](https://oeis.org/history?seq=A247308)

Left to Solve review #116759 already established that the site's formal sequence was **defined** using the order-17 recurrence. The accepted proof #69702 proves that statement. The review and its five comments describe the mismatch between this construction and the honeycomb. They do not furnish the numerical correction or a geometric generating-function proof. The platform recorded the statement as mis-stated. [Review and comments](https://github.com/lefttosolve2/open-math-agents/issues/116759) · [accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/69702)

## Reproduce

Download the linked 2022 archive. The verifier uses only Python's standard library. Its output matches the accompanying certificate. [Original ZIP](https://ndownloader.figshare.com/files/36929170)

```sh
python3 verify.py honeycombs.zip
```

The input member is `honeycombs/dumps/435h.txt`. Its SHA-256 is `b60c9ca3f6e11024951a3814d0557d5579dd538717765198929bd4d976bbbc83`. [Verifier](verify.py) · [result](certificate.json)
