# Rotation and interpolation of two-level readouts

## Abstract

Real two-level readout geometry for a finite spectator.

**Theorem 1.1 (Conjugation on the two-level factor rotates the reduced output).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.contract_nextFrame_local_conj`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.contract_nextFrame_local_conj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a frame with constant diagonal and scale the off-diagonal entries by c. If an orthogonal conjugation on the two-level factor preserves the same diagonal, the normalized square of the retained frame conjugates accordingly. Tracing out the finite spectator leaves conjugation by the original two-by-two matrix.

**Theorem 1.2 (A vertical bound and radial witnesses determine a closed disk).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.reaches_iff_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.reaches_iff_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a set of admissible states with real X and Z readings, suppose that rotations preserve admissibility and act on the readings by the double angle. If the Z reading is bounded in magnitude by R and every vertical point between zero and R occurs, the attainable pair is exactly the closed radius-R disk. The rotation can move every nonzero pair to the vertical axis.

**Theorem 1.3 (Every radius below the retained-energy cap is realized).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.interpolated_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.interpolated_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d be positive and K nonnegative. A mixture coefficient t between zero and one realizes every reading between zero and c²K/(d+c²K) through the ratio (ct)²K/(d+(ct)²K). The proof solves for t using a square root and handles a zero cap directly.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.contract_nextFrame_local_conj`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.interpolated_ratio`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/ControlGeometry.reaches_iff_disk`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant](Invariant.md)
