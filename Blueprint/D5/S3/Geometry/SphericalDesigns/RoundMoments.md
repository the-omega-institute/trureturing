# Normalized round directional moments

## Abstract

Orthogonal invariance of normalized Euclidean surface measure determines its directional moments through degree four. Probability normalization supplies degree zero in positive dimension.

**Theorem 1.1 (Invariance under ambient linear isometries).**

Lean statement: `D5/S3/Geometry/SphericalDesigns/RoundMoments.roundMeasure_measurePreserving`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SphericalDesigns/RoundMoments.roundMeasure_measurePreserving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every linear isometry equivalence of the ambient Euclidean space restricts to a measure-preserving equivalence of the unit sphere. The radial cone construction transfers invariance from Euclidean volume to surface measure, and normalization preserves the equality.

**Theorem 1.2 (The first four moments).**

Lean statement: `D5/S3/Geometry/SphericalDesigns/RoundMoments.round_directional_moments_four`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SphericalDesigns/RoundMoments.round_directional_moments_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In positive dimension d, the first and third moments of the inner product with any vector u are zero. The second moment is the squared norm of u divided by d, and the fourth moment is three times the fourth power of its norm divided by d(d+2).

Reflection gives equal moments for directions of the same norm. The sphere equation determines the second moment. Expanding the fourth powers of the sum and difference of two coordinates gives the mixed square moment, and summing against the sphere equation determines the fourth moment.

## References

- Truth anchor: `D5/S3/Geometry/SphericalDesigns/RoundMoments.roundMeasure_measurePreserving`
- Truth anchor: `D5/S3/Geometry/SphericalDesigns/RoundMoments.round_directional_moments_four`
- Dependency: [D5/S3/Geometry/SphericalDesigns/PolynomialMoments](PolynomialMoments.md)
