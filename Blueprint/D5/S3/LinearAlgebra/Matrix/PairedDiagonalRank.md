# Rank of Paired Diagonal Blocks

## Abstract

A rank formula for paired diagonal blocks.

**Definition 1.1 (Paired diagonal matrix).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.pairedMatrix`

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.pairedMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite index type I and four coefficient functions a, b, c, d on I, the matrix on I ⊕ I has the diagonal blocks diag(a), diag(b), diag(c), diag(d), in row order.

**Theorem 1.2 (Pivot and determinant rank formula).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.rank_pairedMatrix`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.rank_pairedMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a field, suppose every a(i) is nonzero. The rank equals the cardinality of I plus the number of i for which a(i)d(i) differs from b(i)c(i).

Use an invertible lower and upper block factor to reduce the original matrix to diagonal blocks diag(a) and diag(d − ca⁻¹b). The rank of the diagonal matrix counts its nonzero entries. Multiplication by the nonzero pivots converts the second count to the two-by-two determinant condition.

For a coordinate projection D(S) with diagonal the indicator of a finite support S, Mathlib's diagonal rank and multiplication identities give rank D(S) = |S| and D(S)D(T) = D(S ∩ T). Its kernel consists of vectors vanishing on S. In dimension 64, S = {0,9,18,27,36,45,54,63} and T = {42} give ranks 8 and 1 with zero product in both orders.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.pairedMatrix`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PairedDiagonalRank.rank_pairedMatrix`
