# Dencil's endpoint minimum from degree 117

## Abstract

Dencil's full-interval endpoint comparison for odd degrees at least 117.

**Theorem 1.1 (Odd degrees at least 117).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every odd n ≥ 117, 1 < α ≤ 2, and −1 ≤ x ≤ 1, Dencil's sign polynomial satisfies Q(α,n)(−1) ≤ Q(α,n)(x). This is the large-degree range of Conjecture 24.1 in arXiv:2612.04540v1.

Put t = α−1, k = n−2, and x = −cos u. In the limiting secant, write the transformed kernel factor as 1 + (3/4)(x+1)(1−v²). The reflected density supplies the constant term 19/240, and the piecewise polynomial lower density supplies the correction through its (1−v²) moment 19687973/637875000. On −3/4 ≤ x ≤ −1/2 the resulting secant is at least (1699/20000)(1−t). Splitting at cos u = 7/10 bounds the interior smooth error by (73/50)(1−t)/k. Adding the endpoint error and dividing by x+1 leaves a coefficient at most 48/5 in units of (1−t)/k.

The endpoint cross coefficient exceeds 7/32. On the first short arc, the sine expansion gives a normalized gain of at least u²[(29/1000)n²−(13/4)n−5/n³]. On the second, the phase m u with m = n+t is at least 2. Up to π, the sine is bounded by sin 2 ≤ 14/15. Beyond π the denominator gives the required phase bound. The resulting gain is at least 91/800−12/n−(5/2)/n³. Both bounds are positive for n ≥ 117, and the middle-arc gain exceeds 1/10.

The existing right-interval inequality covers 3/4 ≤ x ≤ 1. At α = 2 the polynomial is constant, and at x = −1 the comparison is equality.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLeftMiddleBound](DencilLeftMiddleBound.md)
