# Exact success for orientation-reversing Bloch maps

## Abstract

Exact success for orientation-reversing Bloch maps.

For an improper orthogonal transformation R of three real coordinates, the proper rotation −R has a unitary spinor lift. Conjugating the antipodal density by the lift applies R to the initial Bloch vector.

**Theorem 1.1 (The attainable probability profiles agree).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeHolonomy.improper_bloch_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeHolonomy.improper_bloch_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number of copies and every assigned probability on the promised states, a completely positive trace-nonincreasing branch realizes that profile with antipodal outputs exactly when a branch realizes the same profile with the improper orthogonal outputs. Conjugation by the lift transports a branch in one direction. Its adjoint transports a branch in the other direction. Both preserve trace.

## References

- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeHolonomy.improper_bloch_transport`
- Dependency: [D5/S3/Geometry/Lorentz/SL2CLorentzCover4D](../../Geometry/Lorentz/SL2CLorentzCover4D.md)
- Dependency: [D5/S3/Quantum/PureState/CubeAntipodeOptimality](CubeAntipodeOptimality.md)
