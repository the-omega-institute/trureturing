# Choi characterization of affine channels

## Abstract

The affine matrix image constrains the range of a channel's Choi matrix.

**Theorem 1.1 (Equivalence of affine Kraus support and affine Choi support).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChoiSupport.affine_kraus_iff_choi`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AffineChoiSupport.affine_kraus_iff_choi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complex linear map on cell matrices admits a normalized Kraus family in the image of the complex affine coefficient map exactly when its Choi matrix is positive semidefinite, its output partial trace is the identity, and its range lies in the vectorized affine image.

The Choi matrix is the Gram product of the matrix whose columns are the vectorized Kraus operators. This product has the same range as the column matrix. In the output-first convention, tracing over the output gives the transpose of the sum of the Kraus adjoint products, which is the identity exactly when that sum is the identity.

A positive Choi matrix provides a Kraus family indexed by cell pairs. Each column belongs to the common range, so every operator lies in the affine matrix image. The marginal condition supplies normalization.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AffineChoiSupport.affine_kraus_iff_choi`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/ImageDimension](ImageDimension.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../Foundation/FiniteKrausRepresentation.md)
