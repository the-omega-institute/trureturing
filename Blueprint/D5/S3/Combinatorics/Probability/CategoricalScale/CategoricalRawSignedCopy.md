# Exact intrinsic determinant transfer for arbitrary-rank signed kernel copies

## Abstract

CategoricalRawSignedCopy

This module extracts the actual raw-image lattice factorization and determinant transfer to arbitrary rank, nullity and finite source and destination coordinates. It reuses the integral image factorization, exact signed kernel minor transfer and forced-zero extension theorems of the existing library.

**Theorem 1.1 (Arbitrary-rank exact raw image determinant cap and attainment).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.raw_signed_copy_intrinsic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.raw_signed_copy_intrinsic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A surjective integral source matrix with an attained positive maximal full-minor bound and an exact signed-copy raw kernel induces a genuine integral raw image lattice coordinate matrix of the same nullity. Its equality fibres are exactly those of the raw observation matrix, and the maximal full determinant bound is identical.

**Theorem 1.2 (Exact determinant transfer with explicit forced-zero coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.signed_copy_zero_padded_raw_intrinsic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.signed_copy_zero_padded_raw_intrinsic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjoin an arbitrary finite set of forced-zero coordinates through the existing zero-column padding, transport the copy map to the padded coordinates and apply the generic raw signed-copy result. The exact determinant cap and attainment of the original source matrix are retained.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.raw_signed_copy_intrinsic`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.signed_copy_zero_padded_raw_intrinsic`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement](../CategoricalBoundaryComplement.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalComplementaryDeterminants](../CategoricalComplementaryDeterminants.md)
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension](CategoricalZeroCoordinateExtension.md)
