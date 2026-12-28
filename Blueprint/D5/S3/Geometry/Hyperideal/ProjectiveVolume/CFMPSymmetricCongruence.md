# Exact symmetric congruence and original-Gram stiffness determinant

## Abstract

CFMPSymmetricCongruence

**Theorem 1.1 (Symmetric congruence composition).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ten-coordinate symmetric congruence representation is multiplicative for arbitrary four-by-four matrices over a commutative ring.

**Theorem 1.2 (Original Gram congruence determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_det_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_det_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the literal original six-cosh Gram, the symmetric congruence determinant is the fifth power of the Gram determinant under the stated leading-coordinate positivity premises.

**Theorem 1.3 (Inverse original Gram congruence determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_det_inverse_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_det_inverse_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the nonsingular original Gram under the stated leading-coordinate positivity premises, the symmetric congruence determinant of its inverse is the fifth power of that inverse determinant.

**Theorem 1.4 (Original inverse Gram diagonal).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.gram_inverse_diag`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.gram_inverse_diag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each inverse diagonal equals its explicitly defined complementary face radicand divided by the negative original Gram determinant, assuming the determinant is nonzero.

**Theorem 1.5 (Normalized off-diagonal block determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.normOffJac_det_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.normOffJac_det_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For mutually inverse symmetric matrices with unit diagonal on the original matrix and nonzero inverse diagonal, the product of the inverse diagonal factors times the six-coordinate scaled normalization-block determinant equals the ten-coordinate symmetric congruence determinant.

**Theorem 1.6 (Signed normalized Gram block determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.normOffJac_det_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.normOffJac_det_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For six original cosh coordinates strictly above one and negative original Gram determinant, the scaled normalization block has the exact signed determinant identity with all four complementary face radicands.

**Theorem 1.7 (Complementary-edge permutation determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.oppMat_det`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.oppMat_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit complementary-edge matrix in the original six-slot order has determinant minus one.

**Theorem 1.8 (Exact algebraic stiffness determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.stiffnessMatrix_det`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.stiffnessMatrix_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For six original cosh coordinates strictly above one, negative original Gram determinant, and an arbitrary nonzero six-coordinate diagonal scale, the explicitly defined sine-normalization-cancelled stiffness matrix has determinant equal to the square of the original Gram determinant divided by the product of four face radicands. The theorem is an algebraic matrix identity; the actual angle derivative attachment and global spectral law remain separate analytic arguments.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.gram_inverse_diag`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.normOffJac_det_gram`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.normOffJac_det_identity`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.oppMat_det`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.stiffnessMatrix_det`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_det_gram`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_det_inverse_gram`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSymmetricCongruence.symCong_mul`
- Dependency: [D5/S3/Geometry/Hyperideal/OriginalCosineDeterminantInterface](../OriginalCosineDeterminantInterface.md)
