# Dencil's limiting correlation integral

## Abstract

Dencil's analytic limiting correlation equals the source-weight integral.

In equation (20.4) of arXiv:2612.04540v1, the limiting radial function is g∞(R) = (1+R)^(t−1). Put a = 1+t and P(z) = (1−z)^a, using principal powers. Then P″(−R) = at g∞(R) where 1+R is in the slit plane. The source takes z = −exp(−iu) and x = −cos u. Equivalently z = exp(iθ) and x = cos θ with θ = π−u.

**Theorem 1.1 (Beta moments of the binomial coefficients).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.limitingCoeff_beta`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.limitingCoeff_beta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and k ≥ 0, the coefficient qₖ₊₂ of P is sin(πt) B(k+1−t,2+t)/π. Gamma reflection gives the initial coefficient and Gamma recurrence gives the consecutive ratio (k+1−t)/(k+3).

**Theorem 1.2 (Summability of the weighted moments).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.summable_weighted_limitingCoeff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.summable_weighted_limitingCoeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 the nonnegative terms (k+1)qₖ₊₂ are summable. Summing the differentiated geometric majorant against s^(−t)(1−s)^(1+t) gives the integrable density s^(−t)(1−s)^(t−1).

**Theorem 1.3 (The signed lag as a moment).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.limitingLag_eq_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.limitingLag_eq_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and k ≥ 0, the signed lag a qₖ₊₂ − Σⱼ≥₀ qⱼ₊₂ qⱼ₊ₖ₊₃ is sin(πt)/π times the moment of order k of the weight s^(−t)(1−s)^(1+t)[1−(1−s)^a]/s. The binomial series gives the bracketed difference quotient after summing the coefficient products under the integral.

**Theorem 1.4 (Summation against the Chebyshev kernel).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.hasSum_limitingLag`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.hasSum_limitingLag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and sin θ ≠ 0, the signed lags multiplied by (k+1)Uₖ(cos θ)/(ta²) sum to the integral in (20.4). The Chebyshev factor has absolute value at most 1/|sin θ|, and the difference quotient in the weight is at most a. These bounds justify the integral interchange.

**Theorem 1.5 (Binomial derivative on the closed disk).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.hasSum_limitingCoeff_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.hasSum_limitingCoeff_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and |z| ≤ 1, the differentiated binomial series sums to −a(1−z)^t. The weighted coefficient bound gives uniform convergence on the closed disk, so the identity extends there by continuity.

**Theorem 1.6 (Analytic correlation integral).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.analyticLimitingCorrelation_eq_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.analyticLimitingCorrelation_eq_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and sin θ ≠ 0, let F = P−1 at z = exp(iθ). The quotient −Im(zF′ conjugate(F))/(ta² sin θ) equals the integral in (20.4) at x = cos θ. Absolute convergence permits pairing the coefficient products by positive lag. In particular this applies to 0 < u < π.

**Theorem 1.7 (Removable endpoint at x = −1).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.tendsto_analyticLimitingCorrelation_endpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.tendsto_analyticLimitingCorrelation_endpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 the quotient at θ = π−u tends to the integral at x = −1 as u tends to zero through nonzero values. Near x = −1 the rational kernel is bounded by one on the integration interval. Dominated convergence gives continuity of the integral there, which determines the value of the removable angular quotient.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.analyticLimitingCorrelation_eq_integral`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.hasSum_limitingCoeff_derivative`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.hasSum_limitingLag`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.limitingCoeff_beta`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.limitingLag_eq_moment`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.summable_weighted_limitingCoeff`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.tendsto_analyticLimitingCorrelation_endpoint`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLimitingKernel](DencilLimitingKernel.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation](DencilNormalizedCorrelation.md)
