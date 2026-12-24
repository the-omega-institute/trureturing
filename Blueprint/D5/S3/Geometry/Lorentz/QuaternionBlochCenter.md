# Ordered quaternion filters at the Bloch center

## Abstract

With fixed Pauli coordinates, ordered filters at the Bloch center use the outgoing quotient.

**Theorem 1.1 (Fixed-axis spinor intertwiner).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.spinCoords_filter_neg_k`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.spinCoords_filter_neg_k` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For pure imaginary w and every real quaternion q, the spinor coordinates of F with axis −k agree with spinFilter(w) applied to the coordinates of q. Right multiplication by +k represents the complex unit in the basis (−j, 1).

**Theorem 1.2 (Normalized center of the ordered product).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.outgoing_center`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.outgoing_center` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For pure imaginary w₁ and w₂ with c = 1 − w₁w₂ nonzero, the ordered product spinFilter(w₁) spinFilter(w₂) sends the center to 2 xyz(m)/(1 + normSq(m)), where m = (w₁ + w₂)c⁻¹. The w₂ filter acts first.

**Theorem 1.3 (Sequential normalized center).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.outgoing_center_seq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.outgoing_center_seq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same premises, apply the normalized w₂ filter at the center and then the normalized w₁ filter. The output is 2 xyz(m)/(1 + normSq(m)). The trace at the first step is 1 + normSq(w₂).

When both pure imaginary inputs also have squared norm below one, ordered_polar_factor supplies c ≠ 0. This includes the planar input case. The two input Pauli filters are positive definite and the outgoing parameter has squared norm below one.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.outgoing_center`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.outgoing_center_seq`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochCenter.spinCoords_filter_neg_k`
- Dependency: [D5/S3/Geometry/Hyperbolic/BlochBallKleinModel](../Hyperbolic/BlochBallKleinModel.md)
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBoostFactor](QuaternionBoostFactor.md)
