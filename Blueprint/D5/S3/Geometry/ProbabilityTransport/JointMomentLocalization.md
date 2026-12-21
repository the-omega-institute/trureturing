# Sharp lower witness near three support points

## Abstract

A threshold below a three-point defect yields a two-moment conserving witness.

**Theorem 1.1 (Realizing a strict interpolation defect).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization.exists_two_moment_pairing_gt`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization.exists_two_moment_pairing_gt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take three strictly ordered points in the support of a finite real measure, a continuous readout and a positive budget. If half the absolute interpolation defect at the middle point exceeds d, an integrable signed weight pairs with the readout above the budget times d. Its products with time and with the readout are integrable. Its ordinary integral and time-weighted integral are both zero.

Each support point has positive-mass neighborhoods. Normalize their indicator weights and use the means of time and readout on each neighborhood. The strict interpolation inequality persists for close means. Choosing coefficients from the local time means cancels both moments exactly and respects the absolute-integral budget.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization.exists_two_moment_pairing_gt`
