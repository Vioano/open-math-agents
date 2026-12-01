# Exact finite verification of OEIS A392241

Let $d_1=2$, and choose each next integer as small as possible subject to strict increase and distinctness of the products of all nonempty consecutive blocks. The conjectured billionth term is
$$
d_{1,000,000,000}=1,000,032,642.
$$
The computation also gives $d_{10,000,000}=10,003,376$ and $d_{100,000,000}=100,010,472$. Touch Sungkawichai verified these two earlier values in January 2026. The OEIS entry describes the billionth value as a prediction obtained by keeping products through $10^{20}$. The verification below covers every possible product collision for the finite prefix. Erdős problem 421 asks a separate question about the density of an infinite sequence. [A392241](https://oeis.org/A392241) · [greedy definition A389544](https://oeis.org/A389544) · [original computation and Sungkawichai’s report](https://github.com/teorth/erdosproblems/issues/149) · [Erdős problem 421](https://www.erdosproblems.com/421)

## Reconstruction of the proposed prefix

Write $N=1,000,032,642$. In increasing order from 2 to $N$, omit 16, 352 and 715 and any candidate which equals a product of at least two consecutive previously accepted values. Every such ordinary omission has an immediate witness. To generate all of them, mark the suffix products after accepting each small value, stopping each multiplication as soon as it exceeds $N$. Once the last accepted value has square exceeding $N$, every future block of length at least two ending at a larger value has product exceeding $N$. The implementation processes values through $2\lfloor\sqrt N\rfloor+1$ and checks this stopping condition.

GitHub contributor plby identified the three exceptional omissions in the original discussion. Appending each would repeat an earlier product, as the following equalities show. Each side consists of consecutive accepted values, with the proposed new value appended on the right. The executable recomputes both sides using the reconstructed prefix. [Discussion of the three exceptions](https://github.com/teorth/erdosproblems/issues/149)

| Omitted value | Earlier product | Product ending at the attempted value |
|---:|---|---|
| 16 | $3\cdot4\cdot5\cdot7\cdot8$ | $14\cdot15\cdot16$ |
| 352 | $3\cdot4\cdot5\cdot7\cdot8\cdot9\cdot10\cdot11\cdot13$ | $350\cdot351\cdot352$ |
| 715 | $11\cdot13\cdot14\cdot15\cdot17$ | $714\cdot715$ |

It remains to check that every accepted value is legal. If all block products of the proposed prefix are distinct, each prefix is legal. Since every omitted value between successive terms is illegal when considered, induction identifies the proposed prefix with the greedy sequence.

## Exhaustive bound on equal products

Two intervals of equal product cannot be properly nested, because each factor exceeds 1. If they overlap without nesting, cancel their intersection. The remaining pieces are disjoint contiguous intervals of equal product. Thus it suffices to compare disjoint blocks, the earlier one on the left and the later one on the right. Equal-length blocks have products strictly increasing with their starts. The left block of an equal pair must therefore be longer. A right singleton already has an exclusion witness from the reconstruction whenever its value is an earlier nonsingleton product. We only need to compare blocks of lengths at least two.

Every prime up to $N$ belongs to the prefix since all omissions are composite. If a prime value $q$ occurred in the right block, equality would force it to divide a term of the left block, all of whose terms are less than $q$. The right block therefore lies between successive prime values, including the last partial gap up to $N$. A sieve gives a maximum of $G=281$ consecutive integers without a prime. The right product is at most $N^G$. An increasing block of $L$ integers at least 2 has product at least $(L+1)!$. Direct integer multiplication gives
$$
987!\le N^{281}<988!.
$$
Both blocks therefore have length at most 986.

## Exhaustive comparison

For a block let $p$ be the largest prime factor appearing in its product. Assign the block to its first term $x$ divisible by $p$. The largest prime factor of $x$ is exactly $p$. The other terms before $x$ have largest prime factor strictly less than $p$, and those after $x$ have largest prime factor at most $p$. These conditions enumerate every block assigned to $x$ exactly once. In a disjoint equal pair, the two assigned positions differ, so two multiples of $p$ occur and $p\le N/2$.

For each prime $p\le N/2$, the verifier visits all accepted multiples $x=2p,3p,\ldots$ whose largest prime factor is $p$. It extends through eligible accepted neighbors on both sides up to the length bound. For each length it groups the feasible windows through $x$ by their earliest and latest starts. Their products increase strictly with the starting position, so these two endpoint windows bound the entire group. The verifier then visits $x=p$. A block assigned to the prime value itself can only be the earlier member of a disjoint equal pair. Its length must be at least three, and the largest upper bound among the groups already generated bounds its possible product.

Each product group is enclosed in an integer interval for $2^{32}\log_2 P$. To see why these bounds are rigorous, set $F=2^{60}$. For each dyadic endpoint $t=1+j/2^{16}$, start with mantissas $l=u=Ft$ and exponents $a=b=0$. At step $j'$ maintain
$$
2^a\frac{l}{F}\le t^{2^{j'}}\le 2^b\frac{u}{F},\qquad F\le l,u\le 2F.
$$
Square both bounds, double both exponents and divide the squared mantissas by $F$, rounding the lower down and the upper up. If a resulting mantissa is at least $2F$, halve it with the same outward rounding and add one to that exponent. After 32 steps $a\le2^{32}\log_2 t\le b+1$. The endpoint $t=2$ is exact. For each integer factor, using the neighboring dyadic endpoints and the integer exponent of its leading binary digit yields lower and upper bounds. Summing them gives bounds for the whole product. Unsigned 128-bit integers contain all the squared intermediates, which are at most $2^{122}+2^{60}$. Group sums fit in 64 bits since $L\le986$ and all factors are below $2^{30}$.

The verifier sorts these closed intervals by their lower endpoints. Whenever two groups with different assigned positions and different lengths overlap, it checks every pair of actual windows. Its multiplicative fingerprint sends $2^v u$ with odd $u$ to $uC^v\pmod{2^{64}}$, with the fixed odd integer $C=\mathtt{0x9e3779b97f4a7c15}$. Equal integer products necessarily have equal fingerprints. A matching fingerprint triggers an arbitrary-precision comparison of the two original products. Reproducibility is independent of any probability estimate about the fingerprint.

The complete run covered primes from 2 through 500,016,321. It examined 640,923,475 assigned positions, formed 4,814,325,760 product groups, found 501,678 overlapping pairs of eligible groups and compared 7,817,933 pairs of window fingerprints. There were zero matches. This proves distinctness of every consecutive block product in the reconstructed prefix. It contains 32,641 omissions between 2 and $N$, so its size is $N-1-32,641=10^9$. The program separately checks that each of the three numbers claimed above is accepted and has the indicated rank. [Verifier](verify.cpp) · [full run](verification.log)

## Reproduction

Build the C++20 source with GMP and a compiler supporting unsigned 128-bit arithmetic. The following commands run the complete range on macOS with Homebrew.

```sh
gmp_prefix="$(brew --prefix gmp)"
clang++ -O3 -std=c++20 -I"$gmp_prefix/include" -L"$gmp_prefix/lib" verify.cpp -lgmpxx -lgmp -o verify
./verify
```

On Linux with GMP development headers in the default search path, the build command is `c++ -O3 -std=c++20 verify.cpp -lgmpxx -lgmp -o verify`. The optional positional arguments are an upper bound, the smallest prime to check and the largest prime to check. Running `./verify 100010472` reproduces the previous hundred-million-term result. A match of two exact integer products immediately prints both blocks and exits with code 2. The artifact is a computer-assisted mathematical proof. The project’s Lean root remains a separate formal verification task.
