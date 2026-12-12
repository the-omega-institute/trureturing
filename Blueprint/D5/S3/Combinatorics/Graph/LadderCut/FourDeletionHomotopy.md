# The conditional four-deletion ladder homotopy type

## Abstract

The homotopy type of the four-deletion ladder complex conditional on its signed attachment classes.

**Definition 1.1 (Auxiliary spanning tree).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionAuxiliaryTree`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionAuxiliaryTree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Connectivity of the auxiliary graph gives a spanning tree. Its tree triangles form a contractible subcomplex containing the full one-skeleton.

**Definition 1.2 (Signed attachment classes).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.SignedAttachmentBandClasses`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.SignedAttachmentBandClasses` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the ordered square charts the four bands of each tetrahedron correspond to deletion indices 2, 3, 0, 1. The required class for a surviving deletion is the corresponding sphere class with sign given by deletion parity. A deleted face in the core contributes the identity.

**Theorem 1.3 (Conditional wedge decomposition).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionHomotopy_of_signedAttachmentBandClasses`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionHomotopy_of_signedAttachmentBandClasses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Collapse the tree-triangle subcomplex. Use the original tetrahedron pushout, identifying each tetrahedron with the radial cone on its boundary. The four band classes give the signed projected boundary matrix. The two-sided integral changes of basis realize based wedge equivalences, and the diagonal reduced cone gives c two-spheres and beta plus c three-spheres. Here c is one on the bipartite seam and zero otherwise, and beta is the paper's count for cut size 2n minus 4.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.SignedAttachmentBandClasses`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionAuxiliaryTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionHomotopy_of_signedAttachmentBandClasses`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix](FourDeletionBoundaryMatrix.md)
- Dependency: [D5/S3/Geometry/Gluing/DiagonalReducedMappingCone](../../../Geometry/Gluing/DiagonalReducedMappingCone.md)
- Dependency: [D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary](../../../Geometry/Gluing/OrientedTetrahedronBoundary.md)
- Dependency: [D5/S3/Geometry/Gluing/ReducedMappingCone](../../../Geometry/Gluing/ReducedMappingCone.md)
