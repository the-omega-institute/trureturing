# Dencil's endpoint minimum from degree 61

## Abstract

Dencil's full-interval endpoint comparison for odd degrees at least 61.

**Theorem 1.1 (Odd degrees at least 61).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_61`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_61` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n ≥ 61, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap Q(α,n)(x) − Q(α,n)(−1) is at least normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap vanishes exactly when α = 2 or x = −1. This gives the endpoint inequality in Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 61.

**Theorem 1.2 (Odd degrees at least 67).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_67`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_67` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n ≥ 67, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap Q(α,n)(x) − Q(α,n)(−1) is at least normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap vanishes exactly when α = 2 or x = −1. This gives the endpoint inequality in Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 67.

**Theorem 1.3 (Odd degrees at least 77).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_77`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_77` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For odd n ≥ 77, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap Q(α,n)(x) − Q(α,n)(−1) is at least normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap vanishes exactly when α = 2 or x = −1. This gives the endpoint inequality in Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 77.

For 1 < α < 2, put t = α−1 and x = −cos u. On the unit disk the two radial arguments are e^(−iu) and e^(iu). Their moduli are reciprocal, so one is at most one. The paired bound retains the parameter factors t and t² and controls the difference of the smooth error from its endpoint value. The reflected density gives a limiting secant of at least 2(1−t)/25, strengthened to 179(1−t)/2000 for t ≥ 17/20, with additional linear and quadratic terms in x+1 used on the middle interval.

Cauchy's derivative estimate bounds the removable oscillatory cross quotient at zero. This controls the oscillatory gain on both short arcs, and the middle arc comparison preserves that gain. For 3/4 ≤ x ≤ 1 the Abel comparison gives a lower bound of one hundredth of the second lag weight, which dominates the stated margin.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_61`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_67`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_77`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLeftMiddle77](DencilLeftMiddle77.md)
