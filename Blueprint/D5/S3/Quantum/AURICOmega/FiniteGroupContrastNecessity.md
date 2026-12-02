# The reflected overlap and the contrast boundary

## Abstract

Which signed rational contrasts can saturate the boundary for a finite-group kernel?

**Theorem 1.1 (Necessity from one nonnegative overlap).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity.signed_boundary_iff_of_psd`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity.signed_boundary_iff_of_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a real positive semidefinite kernel on a finite group with unit diagonal and simultaneous left and right translation invariance. Write t = K(1,g), d = K(1,h) − K(g,h), and w = h⁻¹g. Suppose d is rational and d² = 1 − t. Then K(h,w) ≥ 0 whenever d ≠ 0 if and only if both of the following hold. First, (t,d) is one of (0,−1), (0,1), (3/4,−1/2), (3/4,1/2), (1,0). Second, K(h,w) = 0 whenever d ≠ 0.

The squared Gram residual on the boundary is −2d²K(h,w). For nonzero d, the reflected sign forces the residual and the overlap to vanish. Reflection reverses d while preserving K(h,w), and translation gives the residual identity on the kernel row span.

The boundary equation settles d = 0 and d = ±1. Unit Gram vectors give t ≥ −1, hence |d| ≤ √2. Reflect the remaining negative cases to obtain a positive coefficient below two and different from one. The finite-order endomorphism classification leaves one half. At d = 0 the constant-one kernel shows that the reflected reading can be one.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity.signed_boundary_iff_of_psd`
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteOrderContrast](FiniteOrderContrast.md)
