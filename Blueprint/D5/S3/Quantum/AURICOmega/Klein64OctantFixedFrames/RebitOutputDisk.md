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

Take a symmetric real frame with two equally sized finite sectors and constant diagonal a. Suppose U bounds the trace of the square of either diagonal block. Let D be the sum of the squared diagonal entries in one sector, K = U − D, and e the sum of squares in the upper cross block. Write p and q for the sums of squared off-diagonal entries in the two sectors and B = 2D + 2c²e. Each sector trace is D plus its off-diagonal energy, so the cap gives 0 ≤ p,q ≤ K. The absolute Z output after retention c and normalized squaring is at most c²K/(2D+c²(K+2e)). This quantity is at most the radius obtained by setting e to zero.

The two radii agree exactly when c = 0, K = 0, or the upper cross block vanishes. The radius using e is strictly smaller exactly when c is nonzero, K is positive, and the upper cross block has a nonzero entry. Each radius is zero exactly when c = 0 or K = 0, and either case gives Z = 0.

When the radii are positive and B > 0, equality at the bound using e holds exactly when one sector has trace of the square U and the other is a times the identity. Saturation in the first sector gives the positive endpoint, and saturation in the second gives the negative endpoint. At positive radius, equality at the radius calculated with e set to zero requires equality at the actual radius and a vanishing cross block.

When the radii are positive and B = 0, both equal 1 and Z = (p−q)/(p+q). The endpoints +1 and −1 occur exactly when p > 0 with q = 0 and q > 0 with p = 0, respectively. The totalized quotient gives Z = 0 if p = q = 0.

With empty sectors the sums and the Z readout are zero, K = U, and each radius is c²U/(c²U). Lean real division gives zero when c = 0 or U = 0, and one otherwise. At radius one, neither sector trace reaches U and neither signed endpoint is attained.

The following examples use exact rational arithmetic. Symmetry makes the two cross blocks transposes, so their contributions to the trace add as 2e. With diagonal blocks the all-ones 2 by 2 matrix and I₂, upper cross block diag(1, 0), and lower cross block zero, c = 1 and U = 4 give Z = 1/3 while the proposed bound gives 1/4.

The zero-baseline branch needs only positive energy in one sector. At a = 0, take the two diagonal blocks to be the 2 by 2 exchange matrix and the zero matrix, with both cross blocks zero. With c = 1 and U = 3 the Z output and radius are both 1, while the first sector has trace of the square 2.

The common diagonal gives both sectors the same baseline D, which cancels in the numerator. With singleton sectors and A = diag(1, 0), the choices a = U = 1 and c = 0 satisfy both trace caps but give Z = 1 with both radii zero.

The two caps bound the off-diagonal energy in each sector by K. With diagonal blocks J₂ and I₂, where J₂ has all entries one, and zero cross blocks, a = c = 1 and U = 2 satisfy only the second cap. The trace of the first block squared is 4 and Z = 1/3 with both radii zero. Swapping sectors gives Z = −1/3 when only the first cap holds.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.actual_cross_energy_endpoints`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitOutputDisk.reaches_iff_disk`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant](Invariant.md)
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitProductStatistics](RebitProductStatistics.md)
