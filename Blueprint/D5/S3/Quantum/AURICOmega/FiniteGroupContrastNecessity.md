# The reflected overlap and the contrast boundary

## Abstract

Which signed rational contrasts can saturate the boundary for a finite-group kernel?

**Theorem 1.1 (Necessity from one nonnegative overlap).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity.signed_boundary_of_psd_of_reflected_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity.signed_boundary_of_psd_of_reflected_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be a real positive semidefinite kernel on a finite group with unit diagonal and simultaneous left and right translation invariance. Write t = K(1,g), d = K(1,h) − K(g,h), and w = h⁻¹g. If d is rational, d² = 1 − t, and K(h,w) ≥ 0, then (t,d) is one of (0,−1), (0,1), (3/4,−1/2), (3/4,1/2), and (1,0).

The squared Gram residual on the boundary is −2d²K(h,w). For nonzero d, the reflected sign forces the residual and the overlap to vanish. Reflection reverses d while preserving K(h,w), and translation gives the residual identity on the kernel row span.

The boundary equation settles d = 0 and d = ±1. Unit Gram vectors give t ≥ −1, hence |d| ≤ √2. Reflect the remaining negative cases to obtain a positive coefficient below 3/2 and different from one. The finite-order endomorphism result then forces the reflected coefficient to equal one half.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteGroupContrastNecessity.signed_boundary_of_psd_of_reflected_nonneg`
- Dependency: [D5/S3/Quantum/AURICOmega/FiniteOrderContrast](FiniteOrderContrast.md)
