# Independent review of the finite computation

An independent reviewer checked the published OEIS definition, the Left to Solve statement, the original authors’ public discussion, the prime-factor grouping, the integer logarithm bounds, the treatment of singletons and prime centres, and membership of each claimed endpoint. The source reviewed has SHA-256 `8d5999fc55b02bac6c922091071b3aadb9390913234090467edca5441c79a42c`. The reviewer also checked the complete prime range in the final execution log, the three acceptance and rank checks, the factorial length threshold, and the 64-bit arithmetic bounds. The reviewed log has SHA-256 `90239b3140af34ba9a4914690aff951ff342843fab46cb98bf951daf4707c78b`. [Source definition](https://oeis.org/A389544) · [statement about the three ranks](https://oeis.org/A392241) · [earlier computation](https://github.com/teorth/erdosproblems/issues/149) · [full-range execution log](../verification.log)

The reviewer independently enumerated all products of disjoint nonsingleton blocks through 716 in ordinary Python integers. The later block in any collision consists entirely of composite numbers. The maximum run of composite integers is 17, and the size bound therefore allows lengths through 39. Tests used the candidate prefix, the three individual restorations of 16, 352 and 715, and 20 reproducible modifications of composite membership. Four of the 24 prefixes produced a collision. The published interval verifier detected every one.

| Restored value | Starts detected | Lengths detected |
|---:|---|---|
| 16 | 3, 14 | 5, 3 |
| 352 | 3, 350 | 9, 3 |
| 715 | 11, 714 | 5, 2 |

To reproduce these small differential tests, run the following in this directory. The probe includes the published verifier and changes only the chosen acceptance bits for each test. The Python program makes its own candidate list and brute-force comparisons. [Independent enumerator](differential.py) · [probe](probe.cpp) · [results for all cases](results.json)

```sh
gmp_prefix="$(brew --prefix gmp)"
clang++ -O2 -std=c++20 -I"$gmp_prefix/include" -L"$gmp_prefix/lib" probe.cpp -lgmpxx -lgmp -o /tmp/a392241-review-probe
python3 differential.py /tmp/a392241-review-probe /tmp/a392241-review-results.json
```
