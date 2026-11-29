# Full kernel rows from a finite sample

## Abstract

How much of a kernel row does a finite Gram sample determine?

Let K be a kernel over a field F and p a finite tuple. Its sampled matrix G records K on pairs of sample points. The sampled rows are functions on the whole domain. Empty tuples and repeated points are allowed.

**Theorem 1.1 (The exact condition on outside columns).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.outside_columns_mem_range_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.outside_columns_mem_range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every left null vector of G gives a relation among the full sampled rows exactly when each column (K(p(i), x)) for x outside the tuple belongs to the column space of G. Sampled columns are already in that space. Every global row relation restricts to the sample. For an outside column in the range, associativity of matrix multiplication makes its pairing with every left null vector zero. Conversely, every linear functional on the coefficient space has the form of a dot product with a vector, obtained by evaluating the functional on the coordinate basis. If it annihilates the column space, that vector is left null. Thus each outside column annihilated by all left null vectors belongs to the double annihilator, which equals the column space. Over the reals, sample false from the Bool kernel with both rows (0, 1), ordered false then true. The outside column is 1 and escapes the zero column space. The coefficient 1 gives a sampled left relation that fails at true.

**Theorem 1.2 (The exact condition for the rank identity).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.outside_columns_mem_range_iff_rank_map_eq_finrank_span`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.outside_columns_mem_range_iff_rank_map_eq_finrank_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over any field extension E, the rank of the embedded sampled matrix equals the dimension of the global row span over F exactly when every outside column belongs to the column space over F. Restriction gives one inclusion between the spaces of relations. Rank-nullity turns equality of dimensions into equality of these spaces. Extension of scalars preserves the sampled rank. When the condition holds, independence of n rows is equivalent to rank n.

**Theorem 1.3 (Completing prescribed block rows).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.exists_posSemidef_completion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.exists_posSemidef_completion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The mathlib community (2026). *Schur complements of finite matrices*. URL: <https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean#L369-L373>.

*Commentary.*

Over a star-ordered field, a finite matrix with prescribed lower blocks B and G has a Hermitian PSD completion exactly when G is PSD and all columns of B belong to its range. A left annihilator of G extends by zero on the new points. Its quadratic form vanishes on any PSD completion, so its entire product vanishes and it annihilates B. For the converse, choose V with GV = B and pull G back along the block matrix [V | I]. This works for singular G.

**Theorem 1.4 (One-point PSD certificates).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.vecMul_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.vecMul_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Embed F in a star-ordered field E. When G has deficient rank, suppose each outside point admits a PSD completion agreeing with all sampled rows, including their entries at the new point. Completing this single column gives a solution over E. An F-linear retraction of the embedding sends it to a solution over F. At full rank every column already belongs to the range. The field criterion now gives the global row relations. For the Bool kernel equal to −1 at (true, true) and zero elsewhere, sample false. The zero matrix completes the sampled row, although the actual extension has a negative diagonal. Conversely, sampling false twice in the kernel equal to −1 at (false, false) and zero elsewhere gives a zero outside column and rank one. The prescribed negative diagonal precludes a PSD completion.

**Theorem 1.5 (When right null vectors detect the same relations).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.mulVec_zero_iff_row_relation_iff_ker_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.mulVec_zero_iff_row_relation_iff_ker_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right-null law holds for every coefficient vector exactly when the Gram matrix and its transpose have equal kernels. The transpose detects the left-null relations, so the criterion follows by comparing membership for each vector. Sample symmetry suffices. Both kernels also vanish for the nonsymmetric complex PSD matrix [[2, i], [−i, 2]], whose determinant is 3. The matrix is the identity plus the outer product of (1, −i) with its conjugate. The outer product alone gives the singular PSD matrix [[1, i], [−i, 1]]. Its right product with (−i, 1) is zero, while the same combination of its rows is (−2i, 2). Taking both points as the sample, all one-point extensions of either matrix are PSD by pullback.

**Theorem 1.6 (Rank over the coefficient field).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_eq_finrank_span`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_eq_finrank_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gram rank over F equals the F-dimension of the span of the complete sampled rows. The transpose and the global row combination map have the same kernel by the left-null result and hence the same rank by rank-nullity. Transpose preserves rank. For the symmetric real matrix [[0, 1], [1, 0]], sample only the first point. The sampled Gram matrix is positive semidefinite with rank zero, and the full sampled row (0, 1) spans a one-dimensional space. A positive semidefinite completion is impossible because its zero sampled diagonal would force the whole sampled row to vanish.

**Theorem 1.7 (Rank after embedding).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_map_eq_finrank_span`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_map_eq_finrank_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking the rank over E after embedding the entries gives the same F-dimension. Scalar extension preserves the finite dimension of the column space.

**Theorem 1.8 (Independence from the embedded Gram rank).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_map_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_map_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The n selected rows are linearly independent over F exactly when the rank of the Gram matrix over E is n. In particular a real Gram rank budget bounds the number of independent rational rows.

**Theorem 1.9 (Independence from the original Gram rank).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same independence criterion is obtained by taking the Gram rank over F.

## References

- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.exists_posSemidef_completion_iff`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_eq`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_map_eq`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.mulVec_zero_iff_row_relation_iff_ker_eq`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.outside_columns_mem_range_iff`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.outside_columns_mem_range_iff_rank_map_eq_finrank_span`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_eq_finrank_span`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_map_eq_finrank_span`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.vecMul_eq_zero_iff`
