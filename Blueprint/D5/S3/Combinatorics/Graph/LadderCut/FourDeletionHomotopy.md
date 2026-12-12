# The four-deletion ladder homotopy type

## Abstract

The homotopy type of the cut complex at cut size 2n minus 4 for both physical ladder seams.

**Theorem 1.1 (Wedge decomposition).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionHomotopy`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionHomotopy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every n at least five, the physical ladder cut complex at cut size 2n minus 4 is homotopy equivalent to a wedge of c two-spheres and k three-spheres. The count c is one for the circular ladder at even n and the Möbius ladder at odd n, and zero in the other cases. The three-sphere count k is the paper's beta for this cut size plus c.

A spanning tree of the auxiliary graph gives a contractible tree-triangle subcomplex containing the full one-skeleton. Collapse this subcomplex and identify each original tetrahedron with the radial cone on its boundary. The whole attaching loop has the alternating product of the four ordered face classes. In the triangle wedge charts a surviving face supplies its own sphere class and a collapsed face supplies the identity, giving the signed projected boundary matrix.

The two integral changes of basis are realized by based wedge equivalences. In the reduced cone of the resulting block map, the identity block collapses, the unused target spheres remain two-spheres, and the unused source spheres suspend to three-spheres.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy.fourDeletionHomotopy`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix](FourDeletionBoundaryMatrix.md)
- Dependency: [D5/S3/Geometry/Gluing/DiagonalReducedMappingCone](../../../Geometry/Gluing/DiagonalReducedMappingCone.md)
- Dependency: [D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary](../../../Geometry/Gluing/OrientedTetrahedronBoundary.md)
- Dependency: [D5/S3/Geometry/Gluing/ReducedMappingCone](../../../Geometry/Gluing/ReducedMappingCone.md)
