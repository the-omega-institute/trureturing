# Dencil's left and middle interval comparison

## Abstract

Dencil's quantitative endpoint comparison through x = 3/4.

**Theorem 1.1 (Quantitative comparison from degree 117).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLeftMiddleBound.endpoint_minimum_left_middle_of_odd_degree_ge_117`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLeftMiddleBound.endpoint_minimum_left_middle_of_odd_degree_ge_117` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every odd n ≥ 117, 1 < α < 2, and −1 ≤ x ≤ 3/4, the gap Q(α,n)(x) − Q(α,n)(−1) is at least (10033/13455000) normalizer(α,n)² (α−1)(2−α)(x+1). This bound is positive for x > −1, and the gap vanishes at x = −1. The Lean statement uses t = α−1 and odd k = n−2 ≥ 115. Odd degrees 3 through 115 fall outside this theorem.

For 0 < s < 1 and −1 < x < 1, the two-term lower bound for the kernel secant is its derivative at x = −1 multiplied by 1 + 3s(x+1)/(1+s)² = 1 + (3/4)(x+1)(1−v²), where v = (1−s)/(1+s). Integrating against the positive weight for 0 < t < 1 gives a lower bound for the limiting secant. On −3/4 ≤ x ≤ −1/2 the absolute smooth error is at most (73/50)(1−t)/k. The absolute difference from the endpoint error, divided by x+1, is at most (48/5)(1−t)/k.

The smooth gain after subtracting its removable endpoint value is at least (10033/13455000)(1−t)(x+1). The two short-arc bounds and the middle-arc bound give a nonnegative oscillatory gain. Restoring the scale multiplies the smooth gain by normalizer(1+t,k+2)² t.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLeftMiddleBound.endpoint_minimum_left_middle_of_odd_degree_ge_117`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLimitingSecant](DencilLimitingSecant.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation](DencilNormalizedCorrelation.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilSmoothCorrelation](DencilSmoothCorrelation.md)
