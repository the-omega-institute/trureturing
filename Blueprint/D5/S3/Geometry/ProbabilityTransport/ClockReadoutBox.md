# Fitting a closed box to the first paired clock commands

## Abstract

Two endpoint tests and a horizontal overlap decide the first-activation fit.

**Definition 1.1 (The upper second mean at a fixed first mean).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.upperReadout`

*Formalization.* `D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.upperReadout` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write J for log(2) over sqrt(2), d for the product of the first rate and the offset radius, and x for the first mean. The upper bound is the lesser of the ray of slope sinh(2d)/sinh(d) and the hyperbolic bound cosh(d) x + sinh(d) sqrt(J squared + x squared). The earliest offset with enough first-cell response realizes it.

**Theorem 1.2 (An exact test for arbitrary closed readout rectangles).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.first_activation_box_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.first_activation_box_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the first cell responds under the fixed pair, since every other activation is at least four offset radii later. At least one other cell must be available to hold the unused mass. The possible first means extend from zero to J sinh(3d). For first mean x, the second mean ranges from sinh(4d) x / sinh(3d) to the upper readout. The ratio of the two responses decreases with the offset, and continuity fills the interval after the first-cell mass is chosen to keep the first mean fixed.

Intersect the observed first-coordinate interval with the possible first means. A fit requires this intersection to be nonempty, the lower second mean at its left endpoint to be at most the observed upper second limit, and the upper second mean at its right endpoint to be at least the observed lower second limit. For the converse, take the largest first mean in the intersection whose lower second mean stays within the observed upper limit. Its second-mean interval meets the observed interval, and an admissible offset and common table realize a point of intersection. The origin and point rectangles are included.

The criterion applies to exact background-subtracted population means for a common offset and nonnegative unit-mass table. A measured rectangle needs a verified mean-error bound. For the original 64-cell spectral calibration, the critical-line locations follow from D5.S3.Zeros.GRH.riemannHypothesis and the zero ordinate is shared independently of the prepared rates.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.first_activation_box_iff`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ClockReadoutBox.upperReadout`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint](ClockOffsetMidpoint.md)
