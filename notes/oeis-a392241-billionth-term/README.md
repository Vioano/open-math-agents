# The billionth term of A389544

The billionth term of the greedy consecutive-product sequence is **1,000,032,642**. Starting with 2, the sequence always takes the smallest larger integer for which every nonempty consecutive block still has a distinct product. This gives A392241(9), since A392241(n) samples position 10ⁿ. [A392241](https://oeis.org/A392241) · [A389544](https://oeis.org/A389544) · [Left to Solve statement](https://lefttosolve.com/p/oeis-a392241)

| Position in the greedy sequence | Accepted value | History |
|---:|---:|---|
| 10,000,000 | 10,003,376 | Verified by Touch Sungkawichai in January 2026 |
| 100,000,000 | 100,010,472 | Verified by Touch Sungkawichai in January 2026 |
| 1,000,000,000 | **1,000,032,642** | Predicted in OEIS using a product cutoff of $10^{20}$ |

The result follows by finite computation. The verifier checks witnesses for all 32,641 omitted integers through the endpoint. It proves that the accepted prefix has no equal products of distinct consecutive blocks, including products above the original cutoff. The proof gives the reduction, the bound on lengths, the integer arithmetic used in the comparisons and the build command. [Mathematical proof and reproduction](proof.md) · [C++ source](verify.cpp) · [full run](verification.log)

A separately written program verified the entire range a second way. For largest prime factors below 15,625,511, it enumerated 3,904,982,133 actual windows directly. For the remaining primes, it used integer roots to restrict possible equal products and compared 11,186,400 pairs of windows. Both ranges produced zero congruence matches. The archive also includes an independent review with deliberate small counterexamples. [Independent verification](independent/README.md) · [review and differential tests](review/README.md)

In the earlier public discussion, plby identified the exceptional omissions 16, 352 and 715, and Touch Sungkawichai reported testing the greedy sequence to $10^8$. This archive verifies a finite prefix through the billionth term. A full Lean proof of the registered statement remains outstanding. [Original discussion](https://github.com/teorth/erdosproblems/issues/149) · [registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a392241.lean)
