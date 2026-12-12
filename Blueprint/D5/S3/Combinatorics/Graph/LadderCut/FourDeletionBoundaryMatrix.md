# The ordered four-deletion boundary matrix

## Abstract

The relative ordered boundary of a four-deletion ladder complex has an integral identity-block form.

**Definition 1.1 (Ordered face coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.orderedFaceCoordinates`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.orderedFaceCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ordered three-chains have one unit generator per four-vertex face.

**Definition 1.2 (Surviving triangle coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.survivingTriangleCoordinates`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.survivingTriangleCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the ordered triangle coordinates to the triangles outside the tree-triangle subcomplex. This descends to the quotient by the span of its triangle generators. The inverse sends each coordinate vector to the class of its ordered triangle.

**Theorem 1.3 (Signed deletion entries).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a four-face column, a surviving row obtained by deleting vertex j in increasing order has coefficient minus one to the power j, starting at j equal to zero. Different vertices give distinct deleted faces. Rows outside the deleted faces have coefficient zero.

**Theorem 1.4 (A surviving deletion).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_deleted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_deleted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient at a surviving deleted face is the single signed term for that vertex.

**Definition 1.5 (Cokernel of the projected boundary).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedCokernelEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedCokernelEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The third isomorphism theorem identifies the cokernel of the projected boundary with the quotient by the sum of the triangle span and the original boundary range.

**Theorem 1.6 (Integral block form).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedNormalForm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedNormalForm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put t = 0 for the circular seam, which preserves the physical rails, and t = 1 for the Möbius seam, which exchanges them at the wrap. The ladder is bipartite exactly when n + t is even. The odd case has zero cokernel and the even case has cokernel isomorphic to the integers. Integral splitting in the four-face and surviving triangle bases gives invertible row and column changes to an identity block. The remaining zero rows number zero in the odd case and one in the even case.

**Theorem 1.7 (Count of cut facets).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionFacetCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionFacetCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement of a four-face is a disconnected set of size k = 2n − 4. The remaining complements are the connected sets counted by c_k in equation (1.1) of Agarwal, Basak, Dubey and Ghosh, arXiv:2612.16996v1.

**Theorem 1.8 (Count of surviving rows).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionSurvivingTriangleCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionSurvivingTriangleCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement of a triangle face has size k + 1 and contains a disconnected k-set. For this size, all single-vertex deletions are connected exactly when the complement is 2-connected. The triangle count is therefore choose(2n, 3) minus b_(k+1). Removing choose(2n − 1, 2) ordered tree triangles leaves choose(2n − 1, 3) minus b_(k+1) rows.

**Theorem 1.9 (Difference of column and row counts).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionFacetSubSurvivingTriangle_eq_beta`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionFacetSubSurvivingTriangle_eq_beta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pascal's identity and binomial symmetry give choose(2n − 1, k − 1) minus c_k plus b_(k+1) for the signed difference between the cut-facet count and the surviving-row count. This is the paper's beta for either seam.

**Theorem 1.10 (Sizes of the zero and identity blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedBlockCounts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedBlockCounts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write delta for the zero-row count, which is one on the bipartite seam and zero on the other seam. The identity block has size equal to the surviving-row count minus delta. The zero-column count equals the paper's beta plus delta.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionFacetCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionFacetSubSurvivingTriangle_eq_beta`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedBlockCounts`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedNormalForm`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionSurvivingTriangleCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.orderedFaceCoordinates`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_deleted`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedCokernelEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.survivingTriangleCoordinates`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel](FourDeletionEvenCokernel.md)
- Dependency: [D5/S3/LinearAlgebra/IntegralSplit](../../../LinearAlgebra/IntegralSplit.md)
