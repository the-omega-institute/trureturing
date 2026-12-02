# Jordan-weighted finite inversion

## Abstract

Jordan weights control the weighted finite multiples transform with exact factor five halves.

Let b be a complex sequence, and let X_N(b;d) be the sum of b_n over the positive multiples of d not exceeding N. The Jordan function is the existing real-parameter function evaluated at two: J_2(d)=d^2 product_(p|d)(1-p^(-2)), with prime p. All coefficients and transforms in the estimate belong to this same sequence.

**Theorem 1.1 (Universal Jordan energy estimate).**

$$\forall N\in \mathbb{N}, \forall b:\mathbb{N}\to \mathbb{C}, \sum_{1\le n\le N}n^{3}\lvert b_{n}\rvert ^{2}\le \frac{5}{2}N\sum_{1\le d\le N}J_{2}(d)\lvert X_{N}(b;d)\rvert ^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/MobiusJordanCoercivity.weighted_jordan_coercivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite Mobius inversion first bounds the coefficient sum by N sum_(d<=N) A(d)|X_N(b;d)|^2, where A(d)=sum_(n|d)n^2 |mu(d/n)|^2. Reversing the divisors and using the squarefree support of mu gives A(d)=d^2 product_(p|d)(1+p^(-2)). The finite product is obtained by expanding over subsets of the distinct prime factors; no infinite signed Mobius sum is used.

Each positive prime factor contributes a ratio (1+p^(-2))/(1-p^(-2)) greater than one. The product over any finite prime set is therefore at most the complete real Euler product zeta(2)^2/zeta(4)=5/2. Thus A(d)<=(5/2)J_2(d). Multiplication by the nonnegative squared transform and summation give the asserted estimate. At d=0 both weights are zero, and at N=0 both coefficient sums are empty.

For Nyman coefficients c_n one may set b_n=c_n/n^2 on the positive window; the left side then becomes sum_(n<=N)|c_n|^2/n. Identifying the Jordan energy with the complete divisor-jump energy still requires the Jordan divisor identity and the infinite lcm Gram expansion. This estimate alone asserts neither the 75/pi^2 actual-synthesis norm bound nor a Gram eigenvalue bound.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/MobiusJordanCoercivity.weighted_jordan_coercivity`
- Dependency: [D5/S3/Factorization/JordanCototientRecordLimitInfinity](../../Factorization/JordanCototientRecordLimitInfinity.md)
- Dependency: [D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity](MobiusMultiplesCoercivity.md)
