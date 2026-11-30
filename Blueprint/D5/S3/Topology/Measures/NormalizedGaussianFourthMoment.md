# Normalized Gaussian joint fourth moments

## Abstract

Normalized Gaussian joint fourth moments

**Definition 1.1 (Radial direction).**

Lean statement: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.direction`

*Formalization.* `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.direction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every vector x in a finite-dimensional real inner product space, direction x is the inverse of its norm multiplied by x. At x = 0 the value is zero.

**Definition 1.2 (Four directional moment).**

Lean statement: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth`

*Formalization.* `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For four vectors a, b, c and d in the same finite-dimensional real inner product space, the fourth moment is the integral against the standard Gaussian law of the product of their four real inner products with the radial direction.

**Theorem 1.3 (Integrability of four normalized coordinates).**

Lean statement: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.integrable_four`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.integrable_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every four vectors a, b, c and d, the product defining fourth is integrable under the actual standard Gaussian measure. The radial direction has norm at most one and Cauchy–Schwarz bounds the product by the product of the four vector norms.

**Theorem 1.4 (The three pairings).**

Lean statement: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth_orthonormal`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth_orthonormal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any orthonormal basis b indexed by a nonempty finite type I, with decidable equality on I, and every i, j, k and l in I, the fourth moment of b i, b j, b k, b l is the sum of indicators of i=j and k=l, i=k and j=l, and i=l and j=k, divided by N(N+2), with N the cardinality of I. Orthogonal invariance follows from stdGaussian_map. Householder reflection transfers directional fourth moments at equal norms, and the sum and difference of two orthonormal directions give the fourth-power expansion. Parseval and the zero Gaussian mass of the origin determine the coefficient. The argument includes dimension one.

## References

- Truth anchor: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.direction`
- Truth anchor: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth`
- Truth anchor: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.fourth_orthonormal`
- Truth anchor: `D5/S3/Topology/Measures/NormalizedGaussianFourthMoment.integrable_four`
