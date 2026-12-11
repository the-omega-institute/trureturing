# Normalize an ordered quaternion filter away from the center

## Abstract

An ordered quaternion filter rotates an arbitrary admissible Bloch input before the outgoing filter.

**Theorem 1.1 (Normalized ordered action with a positive trace).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral.outgoing_on_input`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral.outgoing_on_input` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take pure imaginary real quaternions w₁ and w₂, and a Bloch vector x in the closed ball. Let c = 1 − w₁w₂ be nonzero. Assume that the real trace of the congruence by the ordered product spinFilter(w₁) spinFilter(w₂) is positive. Write m = (w₁+w₂)c⁻¹ and let z be the coordinates of c x c⁻¹. Here the input x in the quaternion product denotes its pure imaginary representative.

With u = xyz(m), the normalized output is the vector (1 − ‖u‖²)z + 2(1 + ⟨u,z⟩)u divided by 1 + ‖u‖² + 2⟨u,z⟩. The proof derives the raw matrix congruence and uses the real trace to justify the division. Taking x = 0 recovers the outgoing center expression.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral.outgoing_on_input`
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBlochCenter](QuaternionBlochCenter.md)
