# Dencil's left and middle interval comparison from degree 67

## Abstract

Dencil's quantitative endpoint comparison through x = 3/4.

**Theorem 1.1 (Quantitative comparison through x = 3/4).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_from_67`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_from_67` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n ≥ 67, 1 < α < 2, and −1 ≤ x ≤ 3/4, the endpoint gap is at least normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap is positive for x > −1. The Lean statement uses t = α−1 and odd k = n−2 ≥ 65.

**Theorem 1.2 (Quantitative comparison through x = 3/4).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_of_odd_degree_ge_77`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_of_odd_degree_ge_77` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n ≥ 77, 1 < α < 2, and −1 ≤ x ≤ 3/4, the endpoint gap is at least normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap is positive for x > −1. The Lean statement uses t = α−1 and odd k = n−2 ≥ 75.

Put t = α−1, k = n−2 and x = −cos u. On the unit disk the moduli of the two radial arguments are reciprocal. Splitting the larger modulus at 8/5 and 23/10 yields the smooth-error bound 2.064(1−t)/k. An even Schwarz estimate on the intervals u ≤ 0.81 and u ≤ 0.9 then combines with the linear and quadratic corrections to the limiting secant.

Put m = n+t. On 0 < mu ≤ 2 the quadratic oscillatory lower bound has coefficients 279/10000 and 7/4. For 2 ≤ mu ≤ 3, Cauchy's derivative estimate bounds the change from the cross quotient at zero. For mu ≥ 3 the sine ratio is at most 11m/30 on the short arc. Both secondary short arcs have gain at least 1/200, and the middle arc has gain greater than 7/100. The endpoint margin follows for k ≥ 65.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_from_67`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLeftMiddle77.endpoint_minimum_left_middle_of_odd_degree_ge_77`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLimitingSecant](DencilLimitingSecant.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation](DencilNormalizedCorrelation.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilSmoothCorrelation](DencilSmoothCorrelation.md)
