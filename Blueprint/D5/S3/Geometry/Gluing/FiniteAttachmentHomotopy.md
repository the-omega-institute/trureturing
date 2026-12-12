# Homotopy invariance of attachments

## Abstract

Homotopy invariance of attachments via the two ends of a cylinder pushout.

**Definition 1.1 (The topological attachment).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.Attachment`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.Attachment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The attachment is the TopCat pushout of the attaching map and the boundary inclusion.

An attaching homotopy gives a common pushout with a cylinder on each cell. Each endpoint pushout maps into it by inclusion. In the reverse direction evaluate the extended attaching homotopy on the bottom-or-side retract. The endpoint composite is the identity. For the other composite, apply the retraction at height st, then add the remaining height (1-s)t and truncate at one. This fixes the side throughout. Currying into the compact-open space of interval maps gives a jointly continuous deformation by the pushout universal property.

**Definition 1.2 (The coproduct of simplicial inclusions).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialInclusion`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialInclusion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each boundary point is included with its original realization coordinates and cell index.

**Definition 1.3 (Attachments along finite simplicial pairs).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialAttachCongr`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialAttachCongr` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the original coordinate retraction and homotopy extension from FiniteSubcomplexCylinder on each pair, then compose the two endpoint equivalences.

**Definition 1.4 (Based collapse of marked spokes).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialSpokeCollapse`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialSpokeCollapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In each finite cell a convex spoke subcomplex meets the attaching boundary at its marked point, and all marked points have the same attaching image. Straight-line contraction on the spoke and the identity on the boundary paste and extend by the finite cylinder homotopy extension theorem. The resulting deformation descends through the attachment and carries the spoke set into itself at every time. Its endpoint supplies an inverse to the quotient, with both homotopies fixing the respective basepoints.

**Definition 1.5 (The marked ordinary cone chart).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.markedRadialConeHomeomorph`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.markedRadialConeHomeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A boundary vertex supplies a point of the finite boundary realization. The barycentric join chart identifies the height-zero quotient with the coned cell, sends height one to the original boundary, and carries the marked radial interval onto the apex-to-vertex edge.

**Definition 1.6 (The reduced coned-cell model).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.RadialReducedCone`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.RadialReducedCone` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the continuous wedge map to each boundary and attach its coned cell. Collapse the common basepoint together with the marked radial interval of each cell.

**Definition 1.7 (Reduced cone comparison for a wedge).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.radialSpokeCollapse`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.radialSpokeCollapse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every family of finite boundary complexes with a marked vertex in each, the canonical reduction is a based equivalence. The finite relative cylinder proof applies to the concrete spoke edges and includes the empty wedge.

**Definition 1.8 (The coproduct of disk boundaries).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskInclusion`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskInclusion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each summand uses Mathlib's TopCat disk-boundary inclusion.

**Definition 1.9 (Attachments of ordinary disks).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskAttachCongr`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskAttachCongr` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Project each disk cylinder radially away from the point at height two over its centre. The larger of the spatial norm and one minus half the height determines the denominator. The map lands on the bottom or side and fixes both pieces. The same endpoint construction then applies in every dimension, including dimension three.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.Attachment`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.RadialReducedCone`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskAttachCongr`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskInclusion`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.markedRadialConeHomeomorph`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.radialSpokeCollapse`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialAttachCongr`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialInclusion`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialSpokeCollapse`
- Dependency: [D5/S3/Geometry/CompactWedgeFiniteFactor](../CompactWedgeFiniteFactor.md)
- Dependency: [D5/S3/Geometry/FiniteSimplicialJoin](../FiniteSimplicialJoin.md)
- Dependency: [D5/S3/Geometry/FiniteSubcomplexCylinder](../FiniteSubcomplexCylinder.md)
- Dependency: [D5/S3/Geometry/FiniteVertexCylinder](../FiniteVertexCylinder.md)
