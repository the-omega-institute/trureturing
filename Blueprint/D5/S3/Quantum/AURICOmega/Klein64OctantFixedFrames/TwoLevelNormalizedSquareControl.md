# Two-level normalized-square control

## Abstract

Conditional purities govern a two-level readout after a normalized-square update.

**Theorem 1.1 (Conditional purity bounds the vertical readout).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl.next_z_bounded_by_sector_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl.next_z_bounded_by_sector_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real positive semidefinite matrix with positive constant diagonal a on a two-level control and a nonempty finite second factor of size m. Keep the diagonal, multiply off-diagonal entries by c, and divide the square by its trace. The vertical readout is the difference between the two conditional traces of that normalized square.

If both input conditional blocks have square trace at most U, the absolute readout is at most c²(U−ma²)/(2ma²+c²(U−ma²)). The entries between the blocks contribute equally to both traces, so their squares appear only in the denominator. The positive endpoint is attained whenever the first block has square trace U, the second is a times the identity, and the cross block is zero.

**Theorem 1.2 (A rotation law and a vertical interval determine the attainable disk).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl.reaches_iff_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl.reaches_iff_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose a state domain admits rotations acting on the two real readout coordinates by the coefficients s²−t² and 2st for every s²+t²=1. Assume the absolute vertical coordinate is at most R and every point with horizontal coordinate zero and vertical coordinate in [0,R] is attained.

The attainable pairs are precisely the closed disk of radius R. Rotate any attainable pair to the vertical axis to obtain the upper bound. Rotate the attained point on that axis with the target radius to recover the target pair. The origin belongs to the vertical interval and covers the zero-radius case.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl.next_z_bounded_by_sector_purity`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/TwoLevelNormalizedSquareControl.reaches_iff_disk`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant](Invariant.md)
