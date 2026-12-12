# Straightening the ordered tetrahedron pinch

## Abstract

Simultaneous compression and straightening of the four-face pinch.

**Definition 1.1 (Compression of the opposite face).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.oppositeAttachmentHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.oppositeAttachmentHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On this positive patch the actual attaching map deforms to the prescribed compressed reference disk while fixing its entire boundary.

**Definition 1.2 (The based four-face pinch).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinch`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Transport the original pinch to the square quotient using its marked vertex.

**Definition 1.3 (Simultaneous compression on the four faces).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinchCompression`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinchCompression` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each summand compresses in its own square coordinates. The four compressions agree at the common basepoint, giving a homotopy of the charted pinch relative to the square rim.

**Theorem 1.4 (Evaluation of the compressed pinch).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.compressedPinch_apply_face`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.compressedPinch_apply_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each original face the endpoint is its rectangle map into the corresponding summand.

**Definition 1.5 (Simultaneous transverse rescaling).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinchRowHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinchRowHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All face compressions can rescale their rows at once. The resulting homotopy starts at the compressed charted pinch and fixes the full square boundary.

**Theorem 1.6 (Class of the explicit representative).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original charted pinch and the representative with row-scaled outer compressions have equal boundary-relative classes.

**Definition 1.7 (Straightening the actual attachment).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.attachmentStraightening`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.attachmentStraightening` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

After retaining the surviving faces, the actual attaching map deforms to the same representative while fixing the full square boundary.

**Theorem 1.8 (Rectangles in the outer half-fans).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_apply_halfFan`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_apply_halfFan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The representative is the corresponding face loop compressed to [1/4, 1/2] squared in each half-fan parameter square.

**Theorem 1.9 (Rectangle on the opposite patch).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_apply_opposite`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_apply_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same representative is the compressed reference face loop on the positive opposite patch.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.attachmentStraightening`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinch`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinchCompression`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.chartedPinchRowHomotopy`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.compressedPinch_apply_face`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.oppositeAttachmentHomotopy`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_apply_halfFan`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_apply_opposite`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch.straightenedPinch_class`
- Dependency: [D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryChart](OrientedTetrahedronBoundaryChart.md)
