# Inverse-route return and calibration of frame statistics

## Abstract

Inverse-route return and calibration of frame statistics.

**Theorem 1.1 (The observed return event).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the two recorded transports is the identity exactly when the independently conjugated outward transports agree.

**Theorem 1.2 (Five exact collision laws).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All twenty-four proper cube rotations are included. The weighted collision law reduces to the number of quarter turns that fix the native rotation and the number of pairs with equal outward records.

**Theorem 1.3 (Optimality of an edge half turn).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over strictly positive and nonunit slip rates the edge half turn has strictly lower return probability than each other class.

**Theorem 1.4 (The full-record separation at the singular slip rate).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an edge half turn and a slip rate of three quarters the total variation is thirteen sixteenths. The identity event reaches that distance.

**Theorem 1.5 (Observed nonreturn under frame sharing).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The shared component always returns. The nonreturn probability of the mixture is the independent-frame fraction times the nonreturn probability under independent draws.

**Theorem 1.6 (Exact recovery of slip and sharing).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two population nonreturn rates give the inverse formulas when their difference is positive. Zero difference is equivalent to zero slip or certain sharing.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/OctantTraceFrame](OctantTraceFrame.md)
