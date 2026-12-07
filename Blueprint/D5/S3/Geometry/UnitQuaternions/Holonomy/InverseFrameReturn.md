# Inverse-route return and calibration of frame statistics

## Abstract

Inverse-route return and calibration of frame statistics.

**Theorem 1.1 (The observed return event).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, inverse-route return and calibration*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md>.

*Commentary.*

The product of the two recorded transports is the identity exactly when the independently conjugated outward transports agree.

**Theorem 1.2 (Five exact collision laws).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, inverse-route return and calibration*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md>.

*Commentary.*

Each independent frame uses identity with probability 1 − t and each of six oriented quarter turns with probability t/6. The five return probabilities for identity, axis half turn, quarter turn, body-diagonal third turn and edge half turn are 1, 1 − 4t/3 + 2t²/3, 1 − 4t/3 + 5t²/9, 1 − 2t + 4t²/3, and 1 − 2t + 11t²/9, respectively.

**Theorem 1.3 (Optimality of an edge half turn).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, inverse-route return and calibration*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md>.

*Commentary.*

For a common slip rate strictly between zero and one, the actual independent-frame product returns strictly less often for an edge half turn than for any rotation in another class.

**Theorem 1.4 (The full-record separation at the singular slip rate).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, inverse-route return and calibration*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md>.

*Commentary.*

For the shared-frame and independent-frame product laws on the same reference rotation R, total variation is one minus the independent return probability c_R(t). At an edge half turn and slip rate three quarters this is thirteen sixteenths. The identity event attains the distance.

**Theorem 1.5 (Observed nonreturn under frame sharing).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, inverse-route return and calibration*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md>.

*Commentary.*

An input-independent branch selects a shared frame with probability alpha. This branch always returns. Otherwise the independent draws can still agree by chance. The physical probability of nonreturn is the independent-frame fraction times the conditional nonreturn probability.

**Theorem 1.6 (Exact recovery of slip and sharing).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration` (`✓ std3`). ∎

*Citation.* Auric & Lexa (2026). *Omega Unification, Appendix G, inverse-route return and calibration*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md>.

*Commentary.*

Use the same t and alpha, each in the unit interval, for both programs. Write e for the edge-half nonreturn rate and b for the third-turn rate. If d = e − b is positive, then t = 18d/(e + 11d) and 1 − alpha = (e + 11d)²/(36d). Zero difference occurs exactly at zero slip or certain sharing, and both rates vanish there.

The collision and calibration statements come from Auric and Lexa's Omega Unification. This development formalizes the original finite transport and event laws. [Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/zh/appendix-g-prototile-throat-readouts-part-2.md?plain=1#L27) · [English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/73cd6e0d8fb0f5789ee8a2ecd3fc8c913f6050ad/books/omega-unification/en/appendix-g-prototile-throat-readouts-part-2.md?plain=1#L27) · [Original proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437719687)

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.calibration`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_best`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.edge_total_variation_at_singular`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.mixture_nonreturn_calibration`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.native_return_formula`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn.observed_inverse_product`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/NativeRotations](SingularTangentContinuation/NativeRotations.md)
