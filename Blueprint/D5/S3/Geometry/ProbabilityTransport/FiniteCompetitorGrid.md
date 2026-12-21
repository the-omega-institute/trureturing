# Finite competitor grid on an atomic carrier

## Abstract

Between successive carrier points, a signed survival correction is affine in the threshold.

**Theorem 1.1 (Checking a band minimum at the carrier knots).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/FiniteCompetitorGrid.isMinOn_iff_finite_carrier_knots`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/FiniteCompetitorGrid.isMinOn_iff_finite_carrier_knots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take an integrable signed profile on a measure carried by finitely many positive times. The threshold band is closed and nonnegative. A proposed threshold in the band minimizes the correction exactly when its value is at most the value at both band endpoints and every interior carrier knot.

Between two successive test points, each carrier time is at or below the lower point or at or above the upper point. Its truncated linear kernel is therefore affine throughout that gap. Integrating against the profile gives a convex combination of the correction values at the two test points. The test points depend only on the carrier and the band.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/FiniteCompetitorGrid.isMinOn_iff_finite_carrier_knots`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness](CarrierResidualRobustness.md)
