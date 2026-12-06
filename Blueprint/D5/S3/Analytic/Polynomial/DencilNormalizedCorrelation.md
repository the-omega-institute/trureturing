# Dencil's normalized radial correlation

## Abstract

The normalized radial beta split and correlation for Dencil's polynomial.

In Section 20.1 of arXiv:2612.04540v1, write n = k+2, N = k+1, d = N/(N+t), and ρ = B(N,1+t)/B(N+t,1−t). The two kernels g and h have the common factor d/(1+r). Their expectations use the beta laws with parameters (N+t,1−t) and (N,1+t), respectively.

**Theorem 1.1 (The beta mass ratio).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.betaRho_eq_sine_div_prod`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.betaRho_eq_sine_div_prod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1, gamma recurrence and reflection give ρ as sin(πt)/(πt) divided by the two products of 1+t/j, ending at N−1 and N.

**Theorem 1.2 (Bounds on the normalization).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.beta_normalizer_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.beta_normalizer_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1, N/n < d < 1 and 0 < ρ < 1.

**Theorem 1.3 (The left beta expectation).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.normalizedBetaG_eq_principal`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.normalizedBetaG_eq_principal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the slit plane, g is d/(1+r) times the normalized integral of the principal power (1+r/y)^t against the beta weight with parameters (N+t,1−t). The integration variable y is positive on the open interval.

**Theorem 1.4 (Equation (20.2)).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.eval_secondDerivative_neg_eq_normalizedBetaSplit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.eval_secondDerivative_neg_eq_normalizedBetaSplit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n, 0 < t < 1, and r on the slit plane, P″(−r)/(At) = g(r) − ρr^(N+t)h(r), with the principal power.

**Theorem 1.5 (Equation (20.3)).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.Q_div_eq_normalizedBetaCorrelation`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.Q_div_eq_normalizedBetaCorrelation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n, 0 < t < 1, and 0 < u < π, let r = exp(−iu). With weights 1 and 1−s, the integrals of g(sr) multiplied by r give y₁ and b₁. The integrals of s^(N+t)h(sr) multiplied by n give H₁ and H₂. Set y = 1+ty₁, b = 1+tb₁, K = H₁ conj(b) − H₂ conj(y), and C = −Im(y₁−b₁+ty₁ conj(b₁))/sin(u). Then Q(−cos u)/(A²tρ) equals C/ρ + Im(r^(n+t)K)/(n sin(u)) − tρ Im(H₁ conj(H₂))/(n² sin(u)). The extra radial factor raises the exponent from N+t to n+t. The phase has unit norm, so it cancels from the quadratic term.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.Q_div_eq_normalizedBetaCorrelation`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.betaRho_eq_sine_div_prod`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.beta_normalizer_bounds`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.eval_secondDerivative_neg_eq_normalizedBetaSplit`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation.normalizedBetaG_eq_principal`
- Dependency: [D5/S3/Analytic/Polynomial/DencilCorrelation](DencilCorrelation.md)
