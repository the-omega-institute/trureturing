# Dencil's endpoint minimum from degree 117

## Abstract

Dencil's full-interval endpoint comparison for odd degrees at least 117.

**Theorem 1.1 (Odd degrees at least 117).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every odd n ≥ 117, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap Q(α,n)(x) − Q(α,n)(−1) for Dencil's sign polynomial is nonnegative and vanishes exactly when α = 2 or x = −1. This proves the endpoint inequality in Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 117.

For the analytic estimates put t = α−1 with 0 < t < 1, k = n−2, and x = −cos u. In the limiting secant, write the transformed kernel factor as 1 + (3/4)(x+1)(1−v²). The reflected density supplies the constant term 19/240, and the piecewise polynomial lower density supplies the correction through its (1−v²) moment 19687973/637875000. On −3/4 ≤ x ≤ −1/2 the resulting secant is at least (1699/20000)(1−t). Splitting at cos u = 7/10 bounds the interior smooth error by (73/50)(1−t)/k. Adding the endpoint error and dividing by x+1 leaves a coefficient at most 48/5 in units of (1−t)/k.

The endpoint cross coefficient exceeds 7/32. On the first short arc 0 < u ≤ 2/(n+t), the sine expansion gives a normalized gain of at least u²[(29/1000)n²−(13/4)n−5/n³]. On the second short arc 2/(n+t) ≤ u ≤ 73/100, the phase (n+t)u is at least 2. Up to π, the sine is bounded by sin 2 ≤ 14/15. Beyond π the denominator gives the required phase bound. The resulting gain is at least 91/800−12/n−(5/2)/n³. Both bounds are positive for n ≥ 117. The middle-arc gain exceeds 1/10 for 0 < u < π with |cos u| ≤ 3/4.

The left and middle estimates give strictness for 1 < α < 2 and −1 < x ≤ 3/4. On 3/4 ≤ x ≤ 1, the right-interval comparison bounds the gap below by one hundredth of the second lag weight. That weight is positive for 1 < α < 2, so strictness holds through x = 1. At α = 2 the polynomial is constant, and at x = −1 the gap is zero.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLeftMiddleBound](DencilLeftMiddleBound.md)
