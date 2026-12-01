# An independent finite verification of A392241

At positions 10,000,000, 100,000,000 and 1,000,000,000, the greedy sequence A389544 takes the values **10,003,376**, **100,010,472** and **1,000,032,642**, respectively. Both programs below verify that each value occurs in the candidate sequence and count its accepted predecessors. Together they check that every accepted contiguous product is distinct. The OEIS entry credits Touch Sungkawichai with the first two confirmations on January 14, 2026. The exhaustive C++ calculation also covers the ninth term of A392241. [Left to Solve statement](https://lefttosolve.com/p/oeis-a392241) · [A392241](https://oeis.org/A392241) · [A389544](https://oeis.org/A389544) · [prior computation through 10⁸](https://github.com/teorth/erdosproblems/issues/149)

## Reproducing the calculation

From this directory, compile with a C++17 compiler supporting 128-bit integers, GMP with its C++ bindings, and `pkg-config`. These commands create the executables under `/tmp` and check the complete range on one core at a time.

```sh
c++ -O3 -std=c++17 small-primes.cpp -o /tmp/a392241-small $(pkg-config --cflags --libs gmpxx)
c++ -O3 -std=c++17 large-primes.cpp -o /tmp/a392241-large $(pkg-config --cflags --libs gmpxx)
/tmp/a392241-small
/tmp/a392241-large
```

Each executable also accepts `10003376` or `100010472` as its sole argument for shorter checks. For a test with a known collision, run `/tmp/a392241-small --reinsert 16`. It exits with status 2 and reports the equal blocks beginning at 3 and 14. The same command accepts 352 and 715. The full terminal output for the three tests and both exhaustive runs is in [run.log](run.log).

| Common largest prime factor | Method | Full-run work | Equal residues |
| --- | --- | ---: | ---: |
| 2 through 15,625,510 | Sort explicit interval products modulo 2⁶¹−1 within each group | 3,904,982,133 intervals | 0 repetitions within any group |
| 15,625,511 through 500,016,321 | Bound lengths and prime multiplicities by integer roots, then compare residues modulo 2³¹−1 | 11,186,400 pairs of intervals | 0 matching pairs |

## Why the candidate sequence is the greedy sequence

Write $N=1{,}000{,}032{,}642$. Start with every integer from 2 through $N$ available. Omit 16, 352 and 715. Scan candidates in increasing order. Whenever the new accepted value ends a block of at least two accepted terms, mark its product as omitted if the product is at most $N$. Every marked product strictly exceeds its last factor. Once the product of the two most recent accepted values exceeds $N$, every later block of length at least two exceeds it as well. This constructs the candidate list and supplies a witness for every omission of this kind. [candidates.hpp](candidates.hpp)

The three special omissions each complete a product already represented by an earlier block. In order, the identities are

$$14\cdot15\cdot16=3\cdot4\cdot5\cdot7\cdot8,$$
$$350\cdot351\cdot352=3\cdot4\cdot5\cdot7\cdot8\cdot9\cdot10\cdot11\cdot13,$$
$$714\cdot715=11\cdot13\cdot14\cdot15\cdot17.$$

It remains to rule out a collision between accepted blocks. Two equal products of distinct overlapping blocks cancel to a pair of disjoint nonempty blocks with equal products. Strict containment cannot give equality because every factor is at least two. The earlier block must be longer since its factors are strictly smaller. A singleton on the right was already handled by the omission rule. Any other collision therefore gives lengths $u>v\geq2$ and a common largest prime divisor $p$ present in both disjoint blocks. There are two different multiples of $p$ at most $N$, so $p\leq\lfloor N/2\rfloor$.

Every prime value is accepted. The right block cannot contain a prime value, since such a prime would exceed every earlier factor. The sieve finds that at most $G=281$ consecutive integers through $N$ are composite. Consequently $v\leq G$. Distinct integers at least two in a block of length $L$ have product at least $(L+1)!$. Comparison with $N^G$ gives $u\leq F=986$. The maximum gap $D$ between consecutive accepted values is two.

## Explicit enumeration below the prime cutoff

For each $p<\lceil N/64\rceil$, assign every eligible block to its first member $x$ whose greatest prime factor is $p$. Endpoints can range left from $x$ up to the first earlier member with greatest prime factor at least $p$, and right up to the first later member with a factor larger than $p$. These stopping members are excluded. Every eligible block has exactly one such assignment. [small-primes.cpp](small-primes.cpp)

If $x>p$, the block begins above the accepted integer $p$ and contains no prime value. Its length is at most $G$. If $x=p$, the block can serve only as the earlier one and must have length at least three. Let $V$ be the largest eligible length at any centre above $p$. The product through $p$ is at most $N^V$, and its factors are at least $\max(2,p-FD)$. Integer bit-length bounds then give the cap used in the program. The factorial cap $F$ applies throughout.

The code obtains greatest prime factors by sieving odd multiples in increasing prime order. It forms the product of each eligible block modulo $2^{61}-1$ and sorts the residues for the group. A repeated residue triggers a new enumeration of its blocks and GMP compares their full integer products. In the recorded full run, none of the 1,008,507 groups had a repeated residue.

## Integer-root bounds above the prime cutoff

Set $P=\lceil N/64\rceil$. For $p\geq P$, write $Ap$ and $Bp$ for multiples of $p$ in the two blocks, with $1\leq A<B\leq64$. Set $d=u-v>0$. All earlier-block factors are at least $P-FD$, so $(P-FD)^u\leq N^G$. This tightens the length cap to $U=351$. A scan of sorted omissions shows that intervals of width $DU$ in the relevant range contain at most $M=2$ omitted integers. The earlier terms differ from $Ap$ by at most $w_A=u-1+M$, and the later terms differ from $Bp$ by at most $w_B=v-1+M$. [large-primes.cpp](large-primes.cpp)

Define

$$p_0=\left(\frac{B^v}{A^u}\right)^{1/d},\qquad X=\frac{u w_A/A+v w_B/B}{d}.$$

Equality of products implies $|\log(p_0/p)|\leq X/(p-\max(w_A,w_B))$. Indeed, changing the input of a logarithm by $h$ changes its value by at most $|h|$ divided by the smaller input. Apply this to the factors of the two products. The calculation checks $P\geq2(\max(w_A,w_B)+\lceil X\rceil)$. From $e^t-1\leq t/(1-t)$ for $0\leq t<1$ it follows that $|p_0-p|\leq2X$.

For fixed $A,B,d$, $p_0=(B/A)^{v/d}/A$ increases with $v$. Integer power comparisons find all relevant lengths and a GMP integer root gives $\lfloor p_0\rfloor$ exactly. Only primes in the resulting integer interval can yield equal products. For each one, the program enumerates the positions of the two blocks of the specified lengths that contain $Ap,Bp$ and do not cross another prime term greater than $p$. It compares their products modulo $2^{31}-1$. Any equal residue triggers an exact integer comparison. Both branches use the elementary implication from equality of integers to equality of residues.
