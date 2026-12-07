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

Each independent frame uses identity with probability 1 − t and each of six oriented quarter turns with probability t/6. The five return probabilities for identity, axis half turn, quarter turn, body-diagonal third turn and edge half turn are 1, 1 − 4t/3 + 2t²/3, 1 − 4t/3 + 5t²/9, 1 − 2t + 4t²/3, and 1 − 2t + 11t²/9, respectively.

**Theorem 1.3 (Optimality of an edge half turn).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a common slip rate strictly between zero and one, the actual independent-frame product returns strictly less often for an edge half turn than for any rotation in another class.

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

An input-independent branch selects a shared frame with probability alpha. This branch always returns. Otherwise the independent draws can still agree by chance. The physical probability of nonreturn is the independent-frame fraction times the conditional nonreturn probability.

**Theorem 1.6 (Exact recovery of slip and sharing).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the same t and alpha, each in the unit interval, for both programs. Write e for the edge-half nonreturn rate and b for the third-turn rate. If d = e − b is positive, then t = 18d/(e + 11d) and 1 − alpha = (e + 11d)²/(36d). Zero difference occurs exactly at zero slip or certain sharing, and both rates vanish there.

The original inverse-route proof is recorded in the source for formalization request 1623, book issue 6142 comment 7437719687.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations](SingularTangentContinuation/NativeRotations.md)
