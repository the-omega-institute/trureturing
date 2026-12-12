# The reduced cone of a diagonal attaching map

## Abstract

The reduced cone of an identity and zero block splits as a wedge of cube spheres.

**Definition 1.1 (The cube three-sphere).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.CubeSphereThree`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.CubeSphereThree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Collapse the entire boundary of the three-cube to one point.

**Definition 1.2 (The cube basepoint).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.cubeSphereThreeBase`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.cubeSphereThreeBase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the boundary class, represented by the vertex with all coordinates zero.

**Definition 1.3 (A wedge of cube spheres).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.MixedSphereWedge`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.MixedSphereWedge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take one square boundary quotient per cokernel index and one three-cube boundary quotient per kernel index.

**Definition 1.4 (The common wedge point).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.mixedSphereWedgeBase`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.mixedSphereWedgeBase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the shared boundary class of the sphere summands. The distinguished point also defines the basepoint of the empty wedge.

**Definition 1.5 (The block attaching map).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockAttaching`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockAttaching` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Send each identity summand to the matching target summand by the identity. Send each kernel summand to the target basepoint.

**Definition 1.6 (The reduced cone of the block map).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockConeEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockConeEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Contract each identity cylinder and the corresponding target summand by multiplying height by one minus the homotopy time. The remaining target spheres stay fixed. Each kernel cylinder collapses its two end faces and the cylinder over the square boundary, giving the three-cube boundary quotient. The comparison maps are inverse on the mixed wedge and the contraction gives the other point-fixed inverse homotopy.

**Definition 1.7 (The rectangular identity block).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockMatrix`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matching row of an identity column has entry one. Every other entry is zero.

**Definition 1.8 (The matrix realization of the block).**

Lean statement: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockMatrixConeEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockMatrixConeEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The class of a matrix column is the corresponding summand class for an identity column and the trivial class for a kernel column. The point-fixed homotopies of the square quotients glue on the source wedge. Attaching homotopy invariance then compares the resulting cones.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.CubeSphereThree`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.MixedSphereWedge`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockAttaching`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockConeEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockMatrix`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.blockMatrixConeEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.cubeSphereThreeBase`
- Truth anchor: `D5/S3/Geometry/Gluing/DiagonalReducedMappingCone.mixedSphereWedgeBase`
- Dependency: [D5/S3/Geometry/Gluing/CubeSphereWedge](CubeSphereWedge.md)
- Dependency: [D5/S3/Geometry/Gluing/ReducedCylinder](ReducedCylinder.md)
