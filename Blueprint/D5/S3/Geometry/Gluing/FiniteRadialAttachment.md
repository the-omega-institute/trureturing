# Marked radial attachments

## Abstract

Marked radial attachments of finite simplicial boundaries.

**Definition 1.1 (The marked ordinary cone chart).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.markedRadialConeHomeomorph`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteRadialAttachment.markedRadialConeHomeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A boundary vertex supplies a point of the finite boundary realization. The barycentric join chart identifies the height-zero quotient with the coned cell, sends height one to the original boundary, and carries the marked radial interval onto the apex-to-vertex edge.

**Definition 1.2 (Projection onto the original boundary).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.radialBoundaryProjection`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteRadialAttachment.radialBoundaryProjection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Forget the zero apex coordinate on the coned cell's boundary to recover the original realization.

**Definition 1.3 (The reduced coned-cell model).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.RadialReducedCone`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteRadialAttachment.RadialReducedCone` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the continuous wedge map to each boundary and attach its coned cell. Collapse the common basepoint together with the marked radial interval of each cell.

**Definition 1.4 (Reduced cone comparison for a wedge).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.radialSpokeCollapse`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteRadialAttachment.radialSpokeCollapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every family of finite boundary complexes with a marked vertex in each, the canonical reduction is a based equivalence. The finite relative cylinder proof applies to the concrete spoke edges and includes the empty wedge.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.RadialReducedCone`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.markedRadialConeHomeomorph`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.radialBoundaryProjection`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteRadialAttachment.radialSpokeCollapse`
- Dependency: [D5/S3/Geometry/FiniteSimplicialJoin](../FiniteSimplicialJoin.md)
- Dependency: [D5/S3/Geometry/FiniteVertexCylinder](../FiniteVertexCylinder.md)
- Dependency: [D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy](FiniteAttachmentHomotopy.md)
