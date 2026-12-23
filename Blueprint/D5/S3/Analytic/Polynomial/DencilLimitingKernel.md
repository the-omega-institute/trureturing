# The secant of Dencil's limiting kernel

## Abstract

The two-term secant bound for Dencil's limiting correlation kernel.

The kernel in equation (20.4) of arXiv:2612.04540v1 is Kₛ(x) = (1−s²)/(1−2sx+s²)². For 0 ≤ s ≤ 1 and −1 < x < 1, write ξ = x+1 and b = 2sξ/(1+s)². Then 0 ≤ b < 1.

**Theorem 1.1 (Two-term kernel secant bound).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingKernel.limitingKernel_secant_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingKernel.limitingKernel_secant_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ s ≤ 1 and −1 < x < 1, the secant (Kₛ(x)−Kₛ(−1))/(x+1) is at least [4s(1−s²)/(1+s)⁶][1+3s(x+1)/(1+s)²]. This follows from (2−b)−(2+3b)(1−b)² = b²(4−3b) ≥ 0.

**Theorem 1.2 (Chebyshev kernel sum).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingKernel.hasSum_limitingKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingKernel.hasSum_limitingKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ s < 1 and sin θ ≠ 0, the series with terms (k+1)s^k Uₖ(cos θ) sums to Kₛ(cos θ). Taking the imaginary part of exp(iθ)/(1−s exp(iθ))² and dividing by sin θ gives the rational kernel.

**Theorem 1.3 (Integrated secant bound).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLimitingKernel.limitingCorrelationIntegral_secant_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLimitingKernel.limitingCorrelationIntegral_secant_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and −1 < x < 1, the secant of the integral in (20.4) is at least the integral of the pointwise lower bound with the same weight and normalization. The weight is s^(−t)(1−s)^(1+t)(1−(1−s)^(1+t))/s. Bernoulli's inequality bounds the last quotient by 1+t, so s^(−t) controls integrability at zero.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingKernel.hasSum_limitingKernel`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingKernel.limitingCorrelationIntegral_secant_lower`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLimitingKernel.limitingKernel_secant_lower`
