# Cauchy Polynomial Approximation

## Abstract

A boundary norm bound gives a geometric Taylor truncation error and polynomial approximants to the Mellin integrand.

**Theorem 1.1 (Geometric remainder inside a Cauchy circle).**

Lean statement: `D5/S3/Analytic/CauchyPolynomialApproximation.cauchy_taylor_remainder_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/CauchyPolynomialApproximation.cauchy_taylor_remainder_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let r > 0 and let f be complex differentiable on the closed disk of radius r about c. Suppose the norm of f on its boundary sphere is at most M. For any natural d, any 0 ≤ q < 1, and any z with |z−c| ≤ qr, the norm of f(z) minus the Cauchy Taylor sum through degree d is at most M q^(d+1)/(1−q).

The bound for the n-th multilinear coefficient is M/r^n by the Cauchy integral estimate. At z the norm of its evaluation is then at most M q^n. The series represents f(z) since qr < r. Splitting it after degree d and summing the geometric majorant yields the bound. For the classical complex Taylor expansion see NIST DLMF §1.10(i), https://dlmf.nist.gov/1.10#i

**Theorem 1.2 (Polynomial pair for the Mellin integrand).**

Lean statement: `D5/S3/Analytic/CauchyPolynomialApproximation.exists_cpow_polynomial_approximation`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/CauchyPolynomialApproximation.exists_cpow_polynomial_approximation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose f is complex differentiable on the closed unit disk about 3/2 and its boundary norm is at most B. For every natural d and complex s with |s| ≤ A, there exist two real polynomials of degree less than d+1 whose complex combination p(t)+i q(t) approximates f(t)t^(−s−1) throughout [1,2]. The uniform error is B exp((A+1)(log(5/2)+π))·2^(−d).

On the full disk, the real part is at least 1/2 and the modulus lies between 1/2 and 5/2. The principal logarithm therefore gives a holomorphic power factor with norm bounded by exp((A+1)(log(5/2)+π)). Apply the remainder estimate with radius one and ratio one half, and take the real and imaginary parts of each Taylor coefficient. One bound on |s| works for the entire compact parameter set, while the two polynomials may depend on s. The Mellin block uses d = j. https://github.com/the-omega-institute/trureturing-requests/issues/961

## References

- Truth anchor: `D5/S3/Analytic/CauchyPolynomialApproximation.cauchy_taylor_remainder_le`
- Truth anchor: `D5/S3/Analytic/CauchyPolynomialApproximation.exists_cpow_polynomial_approximation`
