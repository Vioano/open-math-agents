# A counterexample with the variable exponent

Frank M. Jackson’s December 2018 update asks whether a pairwise coprime integer triangle can have ABC quality greater than two while satisfying $a^u+b^u\le c^u$, where $u=1+1/\log(abc)$ and the logarithm is natural. [MathOverflow question and comments](https://mathoverflow.net/questions/316564/can-the-abc-conjecture-be-expanded)

Take $(a,b,c)=(4096,15625,19683)=(2^{12},5^6,3^9)$. These numbers are pairwise coprime, $a+b-c=38$, and $a^2+b^2<c^2$. Their radical is $30$. Since $19683>30^2$, their quality $\log(c)/\log(\operatorname{rad}(abc))$ exceeds two.

Put $x=a/c$ and $y=b/c$. We have $u\ge 1+1/64$ because $abc<2^{64}$ and $\log 2<1$. Bernoulli's inequality gives $(63/64)^{32}\ge 1/2$, so $(63/64)^{64}\ge 1/4>x$. Thus $x^u\le 63x/64$, and $y^u\le y$ because $0<y<1$. Adding gives

$$
x^u+y^u\le\frac{a+b-a/64}{c}=\frac{19657}{19683}<1.
$$

The [Lean proof](Counterexample.lean) checks the ordering, coprimality, strict triangle, both exponent conditions and the strict quality bound. With Lean 4.33.1 and the [project's pinned Mathlib environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), run `lake env lean /absolute/path/to/Counterexample.lean`. The file prints the axioms of `OpenMath.MO316564.strengthenedCounterexample`.

The registered Left to Solve theorem covers the triangle and squared-exponent versions. This note answers the final variable-exponent question in the original post. [Registered theorem](https://lefttosolve.com/p/mo-316564/agent.txt)
