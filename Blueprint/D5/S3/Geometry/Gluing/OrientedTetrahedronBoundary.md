# The signed tetrahedron attachment

## Abstract

The signed face classes of the actual ordered tetrahedron attachment.

**Definition 1.1 (The four actual bands).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachmentBand`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachmentBand` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the straightened attaching loop to the four strips between consecutive cuts. Their supported faces have deletion indices 2, 3, 0 and 1 from left to right.

**Definition 1.2 (Decomposition along constant cuts).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachmentBandHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachmentBandHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual attaching map deforms relative to the square rim to the concatenation of the four restrictions, reparametrized onto equal-width strips.

**Theorem 1.3 (The alternating product of ordered face classes).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachment_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachment_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a based loop evaluating pointwise as the actual attaching map in the ordered boundary chart, with the target homeomorphism satisfying the chart-evaluation law, its class is the product of the face classes in deletion order 0, 1, 2 and 3, with factors 1 and 3 inverted. A collapsed face contributes the identity class.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachmentBand`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachmentBandHomotopy`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.attachment_class`
- Dependency: [D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch](OrientedTetrahedronBoundaryPinch.md)
