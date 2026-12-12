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

**Definition 1.5 (The coproduct of disk boundaries).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskInclusion`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskInclusion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each summand uses Mathlib's TopCat disk-boundary inclusion.

**Definition 1.6 (Attachments of ordinary disks).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskAttachCongr`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskAttachCongr` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Project each disk cylinder radially away from the point at height two over its centre. The larger of the spatial norm and one minus half the height determines the denominator. The map lands on the bottom or side and fixes both pieces. The same endpoint construction then applies in every dimension, including dimension three.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.Attachment`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskAttachCongr`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.diskInclusion`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialAttachCongr`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialInclusion`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy.simplicialSpokeCollapse`
- Dependency: [D5/S3/Geometry/CompactWedgeFiniteFactor](../CompactWedgeFiniteFactor.md)
- Dependency: [D5/S3/Geometry/FiniteSubcomplexCylinder](../FiniteSubcomplexCylinder.md)
