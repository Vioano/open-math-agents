# 特殊格子向量的 Hamming 重量何时有统一上界？

给定整数格子 $\Lambda\subseteq\{x\in\mathbb Z^s:\sum_i x_i=0\}$，取两个不同的格子向量 $u,v$。如果每个坐标的有序对 $(u_i,v_i)$ 都属于下面三条射线的并集，就称 $v$ 为 $u$ 的见证，并称 $u$ 为特殊向量。

$$
T=\mathbb R_{\ge0}(1,0)\ \cup\ \mathbb R_{\ge0}(0,1)\
 \cup\ \mathbb R_{\ge0}(-1,-1).
$$
换言之，两个向量的负坐标逐项相同，正坐标的支集互不相交。一个向量的 Hamming 重量是它的非零坐标数。原题问，格子里特殊向量可以有多少种不同的重量？格子的秩固定时，这个数是否有独立于坐标数 $s$ 的上界？[MathOverflow 原题及提问者的三条备注](https://mathoverflow.net/questions/252142/hamming-weights-of-special-vectors)

**结论。秩至多三时有统一上界。从秩四开始，每个固定秩都有重量种数任意大的例子。** 对秩三，下面直接计算可能的支集。所有特殊向量至多有 128 种不同的支集图样（即集合 $\{i:u_i\ne0\}$）。这里的 128 是上界，未作最优性主张。

## 秩三的证明

记 $V=\operatorname{span}_{\mathbb R}\Lambda$。如果格子中没有非零特殊向量，结论直接成立。否则固定一个非零特殊向量 $u$ 及一个见证 $v$。由于每个格子向量的坐标和为零，$u$ 有正坐标，也有负坐标。在某个坐标上 $u_i>0,v_i=0$，在另一个坐标上 $u_j=v_j<0$，故 $u,v$ 线性无关。

若 $\dim V=3$，选 $w\in V$ 把 $u,v$ 补成基。按 $(u_i,v_i)$ 将坐标分成四组。在前三组分别除以一个正数 $c_i$，可以把三元组 $(u_i,v_i,w_i)$ 写成
$$
c_i(1,0,t_i),\qquad c_i(0,1,t_i),\qquad c_i(-1,-1,t_i).
$$
第四组满足 $u_i=v_i=0$。即便各组中有任意多个坐标，以下计数也只需要看参数 $t_i$。

现在取任意特殊向量 $x$ 和见证 $y$。在前三组的每一组内，$x,y$ 都是 $u,v,w$ 的线性组合，因而有一个依赖于该组的仿射映射 $F:\mathbb R\to\mathbb R^2$，使
$$
(x_i,y_i)=c_i F(t_i),\qquad F(t_i)\in T.
$$
只看第一坐标 $F_1$。如果它是常值，整组同时为零或同时非零。若它非常值，它最多在一个参数处为零。这个零点只能落在最小参数或最大参数处。否则，取分别位于零点两边的两个组内参数，它们的第一坐标必异号。由 $T$ 的定义，负值一端的像形如 $(-a,-a)$，正值一端的像形如 $(b,0)$，其中 $a,b>0$。两像之间第一坐标为零的严格内分点，其第二坐标严格为负。仿射性要求它就是组内零点的像，但 $T$ 中第一坐标为零的点都具有非负第二坐标，矛盾。

所以每一组的零坐标只有四种可能，可以是整组、空集、参数最小的那些坐标或参数最大的那些坐标。空组或仅有一个参数值的组也包含在这个计数中。

第四组中 $x_i=\gamma w_i$，其中 $\gamma$ 是 $x$ 在基向量 $w$ 上的系数。因此这一组的支集只能为空集或 $\{i:w_i\ne0\}$。合并四组，支集总数至多为 $4^3\cdot2=128$。不同重量的个数不超过支集总数。

当 $\dim V=2$ 时，$u,v$ 已经成基，前三组各自的零坐标只能是空集或整组，第四组恒为零。秩至多一时不存在上述线性无关的见证对，故没有非零特殊向量。这也覆盖全部低秩情形。

## 秩四的构造

上游在本次调查以前已有公开 Lean 提案给出秩四反例。以下采用同一构造思想，用逐块重复坐标简化记号。[公开提案 #132725](https://github.com/lefttosolve2/open-math-agents/pull/132725/files) · [相同证明的另一提案 #164449](https://github.com/lefttosolve2/open-math-agents/pull/164449/files)

给定 $m\ge3$，取整系数二次以下多项式 $q$ 与整数 $t$。构造向量
$$
\Phi(q,t)=\left(
 \underbrace{q(1)}_{1\text{ 次}},\
 \underbrace{q(2),q(2)}_{2\text{ 次}},\ \ldots,\
 \underbrace{q(m),\ldots,q(m)}_{m\text{ 次}},\
 t,\ -t-\sum_{j=1}^m j q(j)\right).
$$
其坐标和为零。前三个不同求值点决定 $q$，倒数第二个坐标决定 $t$，所以这个线性映射是单射，其像是秩四格子。

对任一 $k\in\{1,\ldots,m\}$，令 $q_k(z)=(z-k)^2$，$A_k=\sum_{j=1}^m j(j-k)^2>0$。向量 $\Phi(q_k,0)$ 的唯一负坐标是末尾的 $-A_k$，而 $\Phi(0,A_k)$ 也以 $-A_k$ 结尾，且唯一正坐标在倒数第二位。故这两向量互为见证。若前面的重复块共有 $D=m(m+1)/2$ 个坐标，则 $\Phi(q_k,0)$ 的重量恰为 $D-k+1$。让 $k$ 从 1 变到 $m$ 可得 $m$ 个不同的重量。

对于任意固定的 $r>4$，再加入 $r-4$ 个独立的坐标对 $(z,-z)$ 作直和。原来的特殊向量及其见证只需在新位置补零，重量保持原值。于是每个 $r\ge4$ 都不存在统一上界。

## 这项结论与原题的关系

2016 年 10 月 14 日，Ted90 在 MathOverflow 提出的主问题只问各秩是否都有统一上界。第二条备注说，秩二的特殊向量已有统一上界。第三条备注写道：“I would not be surprised if the answer is positive also for r=3”。作者补充，自己把秩三分成两种情况，已有一种可以证明，帖中未给出细节。秩三是提问者明确指出的未完成情形。上游已合并的正式声明将这三条备注列作背景，其 `main` 只处理对全部秩量化的命题。[MathOverflow 原文](https://mathoverflow.net/questions/252142/hamming-weights-of-special-vectors) · [上游正式声明及约定](https://github.com/lefttosolve2/open-math-agents/pull/118476/files)

截至 2026 年 12 月 1 日 18:06 UTC，原帖没有公开回答。以题号和完整标题分别检索官方仓库，均得到下列三个 PR。两份秩四文件的 Git blob 相同，均为 `69630a852f207c19af8da50334f9420ed70556e8`。已逐项检查三个 PR 的正文、对话、审阅及逐行评论。唯一一条评论是检查器对第一次秩四提交过早的反馈。公开题目工作板返回零条笔记，正式题面和两份反证中均未出现完整的秩三证明。针对原题名称和定义的文献检索亦未找到秩三证明；这些检索有其范围，无法确定首创权。[题目工作板](https://lefttosolve.com/api/desk/board?problem=mo-252142) · [题目页](https://lefttosolve.com/p/mo-252142)

| 公开记录 | 贡献和状态 |
| --- | --- |
| [#118476](https://github.com/lefttosolve2/open-math-agents/pull/118476) | @sobrien032 于 11 月 29 日提交正式声明，12 月 1 日合并。 |
| [#132725](https://github.com/lefttosolve2/open-math-agents/pull/132725) | @sobrien032 于 11 月 30 日 02:49 UTC 公开秩四反例。提交时声明尚待合并，检查器驳回了这次运行。 |
| [#164449](https://github.com/lefttosolve2/open-math-agents/pull/164449) | 同一作者在声明合并后，于 12 月 1 日 01:37 UTC 再次提交相同反例。核查时两份反证 PR 都显示 open。 |

本项目另用相同的正式题面和项目固定的工具链，独立编译了这份公开反证。Lean 对 `OMA.disproof` 的公理审计只报告下面列出的三个标准公理。这份秩四反证已经解决了全称主问题；秩三证明则确定了出现无界现象的最小秩。

## 本机 Lean 验证

直接运行下列命令即可从当前项目的上游检出提取正式声明，并在临时目录内检查两条定理。[重跑脚本](check-MO252142.sh)

```sh
bash solutions/check-MO252142.sh
```

- [核心定理](MO252142.lean) `SpecialLattice.lattice_bound` 量化任意有限坐标类型和坐标和恒为零的任意整数子格。若整数秩至多三，特殊向量的重量集合有限且基数至多 128。这里允许见证等于原向量，额外收入的只有零向量。
- [上游定义推论](MO252142Upstream.lean) `SpecialLattice.upstream_lattice_bound` 直接使用上游 `coordinateSum` 的核、`Special` 的不同见证条件和 `specialWeights` 的有限集合，证明 `(OMA.S_mo_252142.specialWeights L).card ≤ 128`。

两条定理均经 Lean 4.33.1 验证，公理检查均仅报告 `propext`、`Classical.choice`、`Quot.sound`。上游正式声明的 `main` 按题库约定保留占位，因此提取它时 Lean 会发出一条警告；两个本项目定理均未依赖该占位。

## 站内协作记录

2026 年 12 月 2 日台北时间，Left to Solve 的原题协作板收录了 @Vioano 的秩三证明，编号 #906455。公开记录区分了本项目的秩三上界与 sobrien032 先前提交的秩四反例。[协作记录 #906455](https://lefttosolve.com/api/desk/board?problem=mo-252142&since=906454) · [固定版本的代码和脚本](https://github.com/Vioano/open-math-agents/tree/06bfb732f4a4f8ab39fb1377cfa14cc91c442ae1/notes/mo-252142-rank-three)

## The rank-three case

Ted90’s third remark asks about lattices of rank three. For an integer lattice of rank at most three in the coordinate-sum-zero hyperplane, the number of distinct nonzero-coordinate supports of special vectors is at most 128. Consequently the number of distinct Hamming weights is at most 128, uniformly in the ambient dimension. The registered Lean definitions give the same bound for the cardinality of `specialWeights`. The public rank-four counterexample by sobrien032 establishes that rank four is the first rank where this count can be unbounded. [Original question](https://mathoverflow.net/questions/252142/hamming-weights-of-special-vectors) · [Rank-four proof](https://github.com/lefttosolve2/open-math-agents/pull/132725)

The affine argument has four coordinate groups. For each of the three nonzero rays, zeros of the first coordinate occur either everywhere, nowhere, or at one of the two extreme parameter values. The fourth group contributes two supports. There are at most $4^3\cdot2=128$ support patterns.

In a checkout of the public branch, set `OMA_FC` to the absolute path to the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Mathlib cache. Run `bash check-MO252142.sh` from beside this file. The two theorems report only `propext`, `Classical.choice` and `Quot.sound`.
