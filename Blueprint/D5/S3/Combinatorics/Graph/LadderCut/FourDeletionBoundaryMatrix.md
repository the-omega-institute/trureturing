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

The odd seam has zero cokernel and the even seam has cokernel isomorphic to the integers. Integral splitting in the four-face and surviving triangle bases gives invertible row and column changes to an identity block. The remaining zero rows number zero on the odd seam and one on the even seam.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.fourDeletionProjectedNormalForm`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.orderedFaceCoordinates`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedBoundaryMatrix_deleted`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.projectedCokernelEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.survivingTriangleCoordinates`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel](FourDeletionEvenCokernel.md)
- Dependency: [D5/S3/LinearAlgebra/IntegralSplit](../../../LinearAlgebra/IntegralSplit.md)
