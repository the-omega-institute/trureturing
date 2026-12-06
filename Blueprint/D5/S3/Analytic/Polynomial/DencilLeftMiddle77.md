# Dencil's left and middle interval comparison from degree 77

## Abstract

Dencil's quantitative endpoint comparison through x = 3/4.

**Theorem 1.1 (Quantitative comparison through x = 3/4).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_of_odd_degree_ge_77`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_of_odd_degree_ge_77` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n ≥ 77, 1 < α < 2, and −1 ≤ x ≤ 3/4, the endpoint gap is at least normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap is positive for x > −1. The Lean statement uses t = α−1 and odd k = n−2 ≥ 75.

Put x = −cos u. On the unit disk, the radial arguments e^(−iu) and e^(iu) have reciprocal moduli, so one has modulus at most one. Integrating the two radial bounds before estimating the odd numerator gives a smooth error difference of at most (591/100)(1−t)(1−cos u)/k for 0 < u ≤ 87/100. The reflected limiting density gives a secant of at least 2(1−t)/25. The real-arc estimates use its linear and quadratic corrections.

The removable cross quotient at zero has modulus at most 49/20 by Cauchy's derivative estimate. On the first short arc the oscillatory gain is at least u²[(57/2000)n²−(17/10)n−5/n³]. On the second short arc it is at least 559/5000−(169/20)/n−(5/2)/n³. The gain on the middle arc exceeds one tenth. Restoring the smooth scale multiplies its gain by normalizer(1+t,k+2)² t.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_of_odd_degree_ge_77`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLimitingSecant](DencilLimitingSecant.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation](DencilNormalizedCorrelation.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilSmoothCorrelation](DencilSmoothCorrelation.md)
