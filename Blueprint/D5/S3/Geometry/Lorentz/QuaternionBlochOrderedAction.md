# The normalized action of two ordered quaternion filters

## Abstract

Ordered quaternion filters give a normalized Einstein action, an outgoing centre readout and a signed rotation half-angle.

**Theorem 1.1 (The Einstein action in the two quotient conventions).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_normalized_einstein`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_normalized_einstein` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take pure imaginary real quaternions w₁ and w₂ with squared norms below one. Apply w₂ first. For ‖x‖ ≤ 1, the ordered product has positive real trace before normalization. Set c = 1 − w₁w₂ and s = w₁ + w₂. The left Möbius sum of xyz(w₂) and xyz(w₁) gives c⁻¹s, and reversing the operands gives sc⁻¹, using the pure quaternion representatives. The normalized output is the left Einstein boost of x by the Klein velocity of c⁻¹s followed by conjugation by c. Equivalently, conjugate x by c first and boost by the Klein velocity of sc⁻¹.

**Theorem 1.2 (The centre readout uses the right quotient).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_einstein_center`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_einstein_center` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same strict filter hypotheses, the output at x = 0 is the Klein velocity of sc⁻¹, whose Pauli coordinates before the Klein conversion are the left Möbius sum of xyz(w₁) and xyz(w₂) in that order.

**Theorem 1.3 (The signed half-angle of the rotation).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_signed_half_angle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_signed_half_angle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit lift q = c/‖c‖ has positive real part and induces the same conjugation as c. Set α = arctan(‖xyz(c)‖/c.re) in [0, π/2) and axis = ‖xyz(c)‖⁻¹ xyz(c). Then q.re = cos α and xyz(q) = sin α times the axis, which has unit norm whenever xyz(c) is nonzero. The vector tangent tan α times the axis equals xyz(q)/q.re and equals −(xyz(w₁) × xyz(w₂))/(1 + xyz(w₁)·xyz(w₂)) in the oriented Pauli coordinates.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_einstein_center`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_normalized_einstein`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochOrderedAction.ordered_signed_half_angle`
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBlochEinstein](QuaternionBlochEinstein.md)
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBlochMobius](QuaternionBlochMobius.md)
