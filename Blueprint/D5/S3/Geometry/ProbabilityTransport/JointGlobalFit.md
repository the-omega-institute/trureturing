# A sharp bound on the full support

## Abstract

The support triples determine the global two-moment pairing bound.

**Theorem 1.1 (Uniform pairing bound and three-point tests).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointGlobalFit.all_pairings_le_iff_triples`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointGlobalFit.all_pairings_le_iff_triples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite real measure Q, a continuous readout F, a positive budget rho and a nonnegative tolerance d. Consider signed densities u for which u, w u and u F are integrable, the integrals of u and w u are zero, and the integral of the absolute value of u is at most rho. Every such density pairs with F at most rho times d exactly when the half-interpolation defect is at most d for every ordered triple of distinct support points.

Two distinct support points bound the pair of affine coefficients in a compact set. The finite fitting theorem gives a nonempty intersection for every finite family of closed constraints. The resulting full-support affine fit cancels under the two moments and bounds the pairing. A violating triple gives a strict witness from its neighborhoods.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointGlobalFit.all_pairings_le_iff_triples`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization](JointMomentLocalization.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss](JointMomentTripleLoss.md)
