# OEIS A282794 第三个猜想的反例

取 $k=30\,930\,930$。Mats Granvik 在 2017 年提出的负号判据选中这个编号；数列定义给出的整数为 $-2$，而入选要求是 $-1$。这解决了 A282794 的第三个猜想。原作者报告曾核对前十万个零点。[OEIS A282794](https://oeis.org/A282794) · [Left to Solve 原题](https://lefttosolve.com/p/oeis-a282794)

按原作者 Mathematica 程序的约定，$\gamma_k$ 是黎曼 $\zeta$ 函数在临界线上按正虚部递增排列的第 $k$ 个零点的虚部。记

$$H(t)=\frac{t}{2\pi}\left(\log\frac{t}{2\pi}-1\right)+\frac78.$$

由定义，$k$ 入选等价于 $\lfloor H(\gamma_k)\rfloor-k+1=-1$，即
$$k-2\le H(\gamma_k)<k-1.$$
设 $u=W_0((k-15/8)/e)$。由于 $ue^u=(k-15/8)/e$，有 $H(2\pi e\,e^u)=k-1$。这个阈值和所选零点都大于 $2\pi$。在该区间，$H'(t)=\log(t/(2\pi))/(2\pi)>0$。故猜想中的负号判据只检验 $H(\gamma_k)<k-1$，遗漏定义所需的下界。

直接按编号调用 FLINT 的认证零点程序，所得区间满足
$$-2.05063<H(\gamma_k)-k<-2.05062,$$
$$-0.45108<\gamma_k-2\pi e\exp W_0((k-15/8)/e)<-0.45107.$$
第一条给出定义中的整数为 $-2$，第二条给出猜想中的符号为 $-1$，从而得到反例。[严格区间复算脚本](./verify.py) · [输出](./verification.txt)

Brent 在 1979 年已记录附近 Gram 块 $30\,930\,927$ 的 Rosser 规则例外及 $S(t)$ 的正极值 $2.050625$。这一历史结果给出了寻找反例的位置。Platt 的 LMFDB 数据独立给出相同的编号与虚部 $14253736.6001908701308357668901700004208$，其公布绝对误差为 $2^{-102}$。Platt 和 Trudgian 证明该高度以内临界带的零点都是临界线上的单零点，故此处两种计数一致。[Brent，表 3，页 1369](https://maths-people.anu.edu.au/brent/pd/rpb047.pdf#page=9) · [Platt 数据](https://www.lmfdb.org/zeros/zeta/list?N=30930930&limit=1) · [LMFDB 误差说明](https://www.lmfdb.org/zeros/zeta/Reliability) · [Platt 和 Trudgian](https://doi.org/10.1112/blms.12460)

## Counterexample to Conjecture 3 of OEIS A282794

Take $k=30\,930\,930$. Write $\gamma_k$ for the ordinate of the $k$th zero on the critical line, ordered by positive ordinate, following the source's Mathematica code. With $H$ as above, the sequence definition requires $k-2\le H(\gamma_k)<k-1$. Substituting $u=W_0((k-15/8)/e)$ gives $H(2\pi e\exp u)=k-1$. The function $H$ is strictly increasing above $2\pi$, an interval containing the threshold and this zero. The conjectured negative sign thus tests the upper bound alone. [OEIS A282794](https://oeis.org/A282794) · [Wolfram ZetaZero](https://reference.wolfram.com/language/ref/ZetaZero.html)

Certified ball arithmetic gives $-2.05063<H(\gamma_k)-k<-2.05062$ and $-0.45108<\gamma_k-2\pi e\exp u<-0.45107$. Therefore $\lfloor H(\gamma_k)\rfloor-k+1=-2$, while the sign equals $-1$. This disproves Conjecture 3. The index is a witness, with no claim of minimality. Brent tabulated the nearby positive excursion of $S(t)$ in 1979. [Brent, Table 3](https://maths-people.anu.edu.au/brent/pd/rpb047.pdf#page=9)

Run `uv run --script verify.py` in this directory. At 100-bit precision, FLINT isolates the zero by index using Hardy $Z$ sign changes and Turing's method, independently of the LMFDB row. All assertions compare rigorous enclosures. [Verification code](./verify.py) · [FLINT algorithm](https://flintlib.org/doc/algorithms/special-functions/zeta-zeros.html)
