# Full kernel rows from one-point Gram extensions

## Abstract

How much of a kernel row does a finite Gram sample determine?

Sample n points of a kernel K with coefficients in a field F. Its Gram matrix records the values on pairs from that sample. Each selected row is also a function on the whole point set. Embed F into a star-ordered field E. Assume that adjoining any one point to this sample gives a positive semidefinite Gram matrix over E. Empty samples and repeated sample points are allowed.

**Theorem 1.1 (Vanishing combinations).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.mulVec_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.mulVec_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the involution on E is trivial, a coefficient vector in F annihilates the sampled Gram matrix exactly when it gives a relation among the complete rows. To test the value at one new point, assign that point coefficient zero. Positivity promotes vanishing of the quadratic form to a null-vector identity.

**Theorem 1.2 (Rank over the coefficient field).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_eq_finrank_span`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_eq_finrank_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Gram rank over F equals the F-dimension of the span of the complete sampled rows. For a general involution, the transpose of the Gram matrix detects the row relations. A matrix and its transpose have the same rank.

**Theorem 1.3 (Rank after embedding).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_map_eq_finrank_span`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_map_eq_finrank_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking the rank over E after embedding the entries gives the same F-dimension. Scalar extension preserves the finite dimension of the column space.

**Theorem 1.4 (Independence from the embedded Gram rank).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_map_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_map_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The n selected rows are linearly independent over F exactly when the rank of the Gram matrix over E is n. In particular a real Gram rank budget bounds the number of independent rational rows.

**Theorem 1.5 (Independence from the original Gram rank).**

Lean statement: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same independence criterion is obtained by taking the Gram rank over F.

## References

- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_eq`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.linearIndependent_iff_rank_map_eq`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.mulVec_eq_zero_iff`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_eq_finrank_span`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/KernelRowRank.rank_map_eq_finrank_span`
