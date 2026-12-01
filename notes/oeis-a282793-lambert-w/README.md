# OEIS A282793 · 第三个猜想的反例

**结论。** 取 $k=13\,999\,527$。Mats Granvik 提出的 Lambert $W$ 判据选中这个编号，但按 A282793 的定义，它不属于该数列。这里解决的是该条目的第三个猜想。原作者报告该判据与前十万个零点的数据相符。[OEIS 原始条目](https://oeis.org/A282793) · [Left to Solve 原题](https://lefttosolve.com/p/oeis-a282793)

按原作者代码中 Mathematica 的 ZetaZero[k] 约定，记 $\gamma_k$ 为黎曼 $\zeta$ 函数在临界线 $\Re(s)=1/2$ 上按正虚部从小到大的第 $k$ 个零点的虚部。对本文的编号，按临界带内全部非平凡零点计数也得到同一个单零点。[Wolfram 的 ZetaZero 定义](https://reference.wolfram.com/language/ref/ZetaZero.html) · [Platt–Trudgian](https://doi.org/10.1112/blms.12460)

令

$$H(t)=\frac{t}{2\pi}\left(\log\frac{t}{2\pi}-1\right)+\frac78.$$

按数列定义，$k$ 入选当且仅当 $\lfloor H(\gamma_k)\rfloor-k+1=1$，也就是 $k\le H(\gamma_k)<k+1$。另一方面，令 $u=W_0((k-7/8)/e)$，则 $u e^u=(k-7/8)/e$，于是 $H(2\pi e\,e^u)=k$。由于 $H'(t)=\log(t/(2\pi))/(2\pi)>0$ 对 $t>2\pi$ 成立，原猜想的正号判据等价于 $H(\gamma_k)>k$。它遗漏了区间上界。

对上述 $k$，本机使用 FLINT 的 Arb 严格区间运算，直接按编号隔离零点。所得区间满足

$$1.00413<H(\gamma_k)-k<1.00414,$$
$$0.45397<\gamma_k-2\pi e\exp W_0((k-7/8)/e)<0.45399.$$

第一条给出 $\lfloor H(\gamma_k)\rfloor-k+1=2$，第二条给出猜想右边的符号为 $+1$。这就构成反例。[复算脚本](./verify.py) · [LMFDB 的同一编号](https://www.lmfdb.org/zeros/zeta/list?N=13999527&limit=1)

**认证与来源。** FLINT 在 Hardy $Z$ 函数上寻找变号，并用 Turing 方法校准零点计数，以确认隔离区间包含的零点是单零点且编号正确。我们以 100 位二进制精度独立重算。Platt 的 LMFDB 表给出 $\gamma_k=6820051.8909855008717960249913127374968$，公布的绝对误差为 $2^{-102}$。Platt 与 Trudgian 证明直到 $3\times10^{12}$ 高度的全部非平凡零点都在临界线上且为单零点，因此本例中按重数或按不同零点编号一致。Brent 的 1979 年论文已经记录了附近编号 $13\,999\,525$ 的首个 Rosser 规则例外及 $S(t)$ 的极值 $-2.004138$。本例把这一已有异常用于检验 2017 年提出的数列判据。[FLINT 的零点算法](https://flintlib.org/doc/algorithms/special-functions/zeta-zeros.html) · [LMFDB 可靠性](https://www.lmfdb.org/zeros/zeta/Reliability) · [Platt–Trudgian](https://doi.org/10.1112/blms.12460) · [Brent，表 3](https://maths-people.anu.edu.au/~brent/pd/rpb047.pdf)

## Counterexample to Conjecture 3 of OEIS A282793

Let $\gamma_k$ be the ordinate of the $k$th zeta zero on the critical line in order of increasing positive ordinate, as in the original Mathematica code. At the index used here it is also the $k$th nontrivial zero in the upper critical strip, counted with multiplicity. Let $H$ be the function defined above. The defining floor condition is equivalent to $k\le H(\gamma_k)<k+1$. On $t>2\pi$, the function $H$ is strictly increasing. Writing $u=W_0((k-7/8)/e)$ gives $H(2\pi e\exp u)=k$ by $u\exp u=(k-7/8)/e$. Thus Conjecture 3's positive-sign condition tests only whether $H(\gamma_k)>k$. [OEIS A282793](https://oeis.org/A282793)

Take $k=13\,999\,527$. Certified Arb enclosures give $1.00413<H(\gamma_k)-k<1.00414$ and $0.45397<\gamma_k-2\pi e\exp u<0.45399$. The defining integer is therefore $2$, while the conjectured sign is positive. This disproves Conjecture 3. The witness uses a zero in the vicinity of Brent's classical first exception to Rosser's rule. The Platt table independently certifies the same indexed zero. [Brent, Table 3](https://maths-people.anu.edu.au/~brent/pd/rpb047.pdf) · [Platt data](https://www.lmfdb.org/zeros/zeta/list?N=13999527&limit=1) · [Data reliability](https://www.lmfdb.org/zeros/zeta/Reliability)

Run `uv run --script verify.py` from this directory. The script computes the zero by index using FLINT, independently of the tabulated decimal value. Its assertions use rigorous ball comparisons. The certificate is a validated numerical computation with FLINT. [Verification code](./verify.py) · [FLINT algorithm and Turing verification](https://flintlib.org/doc/algorithms/special-functions/zeta-zeros.html)

The accompanying [Lean lemmas](Threshold.lean) prove the floor criterion and monotonicity using Mathlib. In particular, `A282793.witness_band` derives the discrepancy and the positive threshold sign from the stated interval bounds. FLINT supplies the indexed zero enclosure separately. The numerical evidence and the real-variable implication can therefore be audited separately. The station recorded the certified witness in [DONE note #906419](https://lefttosolve.com/api/desk/board?problem=oeis-a282793&since=906418).
