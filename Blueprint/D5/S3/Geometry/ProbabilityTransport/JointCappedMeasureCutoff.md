# The fixed-slope cost for a finite cap measure

## Abstract

A cutoff gives the exact fixed-slope cost for a compact capped measure pair.

**Theorem 1.1 (An attained weighted cutoff).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff.exists_fixed_slope_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff.exists_fixed_slope_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty compact real carrier, subtract the slope times time from the continuous readout. The deficit is the difference between the maximum of that corrected readout and its value at each time.

With a finite supported cap and a nonnegative budget, the fixed-slope maximum equals the minimum over nonnegative cutoffs of half the budget times the cutoff plus the cap integral of the excess deficit. There is a cutoff whose strict upper tail has mass at most half the budget. At a positive cutoff the closed upper tail covers that mass.

Use the cap on the strict upper tail and a fraction of its restriction to the cutoff level. At zero cutoff the strict tail alone suffices. Place the same mass at a maximizer of the corrected readout. This constructs an admissible pair attaining the scalar bound.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff.exists_fixed_slope_cutoff`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedCompactDual](JointCappedCompactDual.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/OneSidedSurvivalCorrection](OneSidedSurvivalCorrection.md)
