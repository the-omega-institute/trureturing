# A sharp bound on the full support

## Abstract

The support triples determine the global two-moment pairing bound.

**Theorem 1.1 (Uniform pairing bound and three-point tests).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointGlobalFit.all_pairings_le_iff_triples`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointGlobalFit.all_pairings_le_iff_triples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite real measure, a continuous readout, a positive budget and a nonnegative tolerance, the uniform pairing bound is equivalent to requiring every ordered support triple's half-defect to meet the tolerance.

Two distinct support points bound the pair of affine coefficients in a compact set. The finite fitting theorem gives a nonempty intersection for every finite family of closed constraints. The resulting full-support affine fit cancels under the two moments and bounds the pairing. A violating triple gives a strict witness from its neighborhoods.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointGlobalFit.all_pairings_le_iff_triples`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization](JointMomentLocalization.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss](JointMomentTripleLoss.md)
