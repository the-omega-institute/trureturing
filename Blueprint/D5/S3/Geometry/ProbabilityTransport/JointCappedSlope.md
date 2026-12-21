# Finite slopes for capped two-moment loss

## Abstract

Pairwise crossings suffice for the attained capped two-moment certificate.

**Theorem 1.1 (Attainment at a residual crossing or zero).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedSlope.exists_primal_finite_slope_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedSlope.exists_primal_finite_slope_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix nonempty finite labelled real times and readouts, with nonnegative baseline masses and a nonnegative absolute-cost budget. The maximum over capped mass changes with both moments zero equals the minimum canonical cutoff cost at zero slope and at all crossings of two residual lines with distinct times. At each of these slopes, use the deficits of the individual labels as the cutoff candidates.

At a minimizing slope, choose the largest observed deficit at or below an optimal cutoff. This preserves its weight inequalities. Compare the nearest candidate slope with its reflection about the minimizing slope. Neither comparison reverses a residual order, and the same cutoff label then gives an affine midpoint identity. Both endpoint costs bound the primal maximum from above, so both attain it.

The closed comparisons allow new ties at a crossing. A pair with equal times has a constant residual difference. If all times coincide, zero slope alone suffices.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedSlope.exists_primal_finite_slope_cutoff`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointCappedCutoff](JointCappedCutoff.md)
