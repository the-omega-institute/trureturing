# A sharp one-rebit output disk

## Abstract

The attainable one-site readout after a normalized-square step.

**Theorem 1.1 (The reachable X and Z components form a closed disk).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William K. Wootters (2012). *Entanglement Sharing in Real-Vector-Space Quantum Theory*. DOI: [10.1007/s10701-010-9488-1](https://doi.org/10.1007/s10701-010-9488-1). URL: <https://arxiv.org/abs/1007.1479>.

*Commentary.*

Take at least two rebits and fix all initial real rank-one product statistics to those of the uniform state. Positive semidefiniteness and those statistics give trace one. Keep the computational diagonal, multiply off-diagonal entries by c, and divide the square by its trace.

With m the dimension of one block conditioned on the first bit, the exact radius in the X and Z plane is c²(m−2)/(4+c²(m−2)). The two-rebit case and zero retention both give the origin. The formula holds for all real c. A dephasing mixture uses c between zero and one.

Apply the paired purity bound to the two conditional blocks. Squared cross-block entries cancel in the Z numerator and enter the denominator. The bound is attained by one rank-two Wootters block and one uniform block. Their product statistics agree with the uniform state. Mix the attaining state with the uniform state to fill the radii, and conjugate by a real orthogonal matrix on the first site to obtain every direction.

**Theorem 1.2 (The actual cross-block energy tightens the vertical endpoint).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.actual_cross_energy_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.actual_cross_energy_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a symmetric real frame with two equally sized nonempty sectors and constant nonzero diagonal a. Suppose U bounds the trace of the square of either diagonal block. Let D be the sum of the squared diagonal entries in one sector, K = U − D, and e the sum of squares in the upper cross block. The absolute Z output after retention c and normalized squaring is at most c²K/(2D+c²(K+2e)). This quantity is at most the radius obtained by setting e to zero.

When c is nonzero and K is positive, the two radii agree exactly when every entry of the cross block is zero. The radius using e is strictly smaller exactly when the cross block has a nonzero entry.

When c is nonzero and K is positive, equality at the bound using e holds exactly when one sector has trace of the square U and the other is a times the identity. Saturation in the first sector gives the positive endpoint, and saturation in the second gives the negative endpoint. Equality at the radius calculated with e set to zero also requires the cross block to vanish.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.actual_cross_energy_endpoints`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant](Invariant.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitProductStatistics](RebitProductStatistics.md)
