# Residual robustness under ordinary mass conservation

## Abstract

The exact residual gap comparison for errors conserving ordinary mass.

**Theorem 1.1 (Intersecting the slope intervals on the carrier).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/OrdinaryMassRobustness.stable_iff_mass_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/OrdinaryMassRobustness.stable_iff_mass_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a nonzero finite carrier on a ray with strictly positive lower bound at most the left cut. Fix an integrable density, a proposed threshold in the closed band, and a strictly positive reciprocal error budget. The signed integrable errors have zero ordinary integral.

For each competitor let D be its original residual gap from the proposed threshold and F the hinge at the proposed threshold minus the hinge at the competitor. The proposed threshold survives precisely when D is nonnegative and the essential supremum of (F minus D over the budget) divided by time is at most the essential infimum of (F plus D over the budget) divided by time.

The overlapping intervals admit a common slope. Its time-linear term integrates to zero in the reciprocal pairing, because ordinary mass is preserved. If the essential bounds cross, two positive-measure sets with opposite strict inequalities support equal ordinary masses of opposite signs. Scaling their difference to the reciprocal budget violates the residual gap.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/OrdinaryMassRobustness.stable_iff_mass_interval`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CarrierResidualRobustness](CarrierResidualRobustness.md)
