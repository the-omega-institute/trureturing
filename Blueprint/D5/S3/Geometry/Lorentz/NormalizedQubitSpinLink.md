# Normalized qubit spin links

## Abstract

A compatible spin link between full-rank qubit densities has a unique middle rotation for each fixed spin lift.

**Theorem 1.1 (The special-unitary factor).**

Lean statement: `D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.blochFilter_iff_existsUnique_su2`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.blochFilter_iff_existsUnique_su2` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and Y be positive definite complex two-by-two matrices of trace one. Use the positive square roots of their determinant-one lifts as the source and target boosts. For a fixed determinant-one spin matrix A, the Bloch filter carries the coordinate of X to that of Y if and only if A is the target boost times a special-unitary matrix times the inverse source boost. The middle matrix is unique for the given A.

Normalize the congruence relation by the positive determinant square roots. Conjugating the resulting relation by the two boosts gives preservation of the identity, which characterizes the special-unitary middle matrix.

**Theorem 1.2 (The trace factor).**

Lean statement: `D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.blochFilter_traceFactor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.blochFilter_traceFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a determinant-one spin matrix carrying a positive definite trace-one input X to a positive definite trace-one output Y under the Bloch filter, the trace of the unnormalized congruence is the positive square root of the ratio det X / det Y. Taking determinants of the congruence relation determines its positive scalar.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.blochFilter_iff_existsUnique_su2`
- Truth anchor: `D5/S3/Geometry/Lorentz/NormalizedQubitSpinLink.blochFilter_traceFactor`
- Dependency: [D5/S3/Geometry/Hyperbolic/BlochBallKleinModel](../Hyperbolic/BlochBallKleinModel.md)
- Dependency: [D5/S3/Geometry/Lorentz/SL2CLorentzCover4D](SL2CLorentzCover4D.md)
