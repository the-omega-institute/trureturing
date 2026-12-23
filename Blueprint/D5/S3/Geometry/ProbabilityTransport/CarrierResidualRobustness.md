# Exact robustness of a residual minimum on a finite carrier

## Abstract

A sharp error bound for each competing threshold on a fixed carrier.

**Theorem 1.1 (An essential-supremum test for preserving a minimum).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness.stable_iff_essential_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness.stable_iff_essential_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite carrier measure on a ray bounded away from zero. For a competing threshold t, consider the absolute difference of the positive parts of w minus t and w minus the proposed threshold q. The essential supremum of this difference on the carrier is finite.

The threshold q remains a minimum for every signed integrable density error whose reciprocal norm is at most the budget exactly when every residual difference from q to t covers the budget times that essential supremum.

The essential supremum bounds the change of each residual difference. To prove necessity, choose a level below it and concentrate signed density on the corresponding positive-measure set. Reciprocal normalization gives the entire budget on this set. The sign of the perturbation is chosen according to the order of q and t.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness.stable_iff_essential_gap`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ResidualBandStability](ResidualBandStability.md)
