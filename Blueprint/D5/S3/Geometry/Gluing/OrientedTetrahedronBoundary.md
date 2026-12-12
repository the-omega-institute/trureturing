# The ordered tetrahedron boundary

## Abstract

An explicit chart for the ordered tetrahedron boundary.

**Definition 1.1 (The boundary chart).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the ordered triangle as a parameter disk. When its minimum coordinate is at least one sixth, double the three coordinates and subtract one third to reach the face opposite vertex zero. In the outer region the minimum determines the weight of vertex zero, and the normalized residual coordinates determine the point on the rim of the opposite face. The quotient of the parameter disk is homeomorphic to the actual simplicial boundary.

**Theorem 1.2 (The marked vertex).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_base`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The collapsed square boundary maps to vertex zero in the original ambient coordinates.

**Theorem 1.3 (The positive patch opposite vertex zero).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_oppositePatch`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_oppositePatch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square patch has coordinates one third plus half the reference coordinates. Its image under the whole-boundary chart is precisely the original ordered opposite face.

**Definition 1.4 (Compression of the opposite face).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.oppositeAttachmentHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.oppositeAttachmentHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On this positive patch the actual attaching map deforms to the prescribed compressed reference disk while fixing its entire boundary.

**Definition 1.5 (The based four-face pinch).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chartedPinch`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chartedPinch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Transport the original pinch to the square quotient using its marked vertex.

**Definition 1.6 (Simultaneous compression on the four faces).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chartedPinchCompression`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chartedPinchCompression` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each summand compresses in its own square coordinates. The four compressions agree at the common basepoint, giving a homotopy of the charted pinch relative to the square rim.

**Theorem 1.7 (Evaluation of the compressed pinch).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.compressedPinch_apply_face`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.compressedPinch_apply_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each original face the endpoint is its rectangle map into the corresponding summand.

**Theorem 1.8 (Original coordinates on the three outer patches).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_fanPatch`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_fanPatch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The radial parameter is the weight of vertex zero. The angular parameter divides the remaining weight between the two other vertices in their original order.

**Theorem 1.9 (Orientation in deletion order).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.fan_orientation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.fan_orientation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed areas in the parameter triangle have signs negative, positive and negative on the three outer faces, compared with their ordered barycentric coordinates. The affine inner patch has positive sign.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_base`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_fanPatch`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chart_oppositePatch`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chartedPinch`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.chartedPinchCompression`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.compressedPinch_apply_face`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.fan_orientation`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary.oppositeAttachmentHomotopy`
- Dependency: [D5/S3/Geometry/Gluing/TetrahedronFacePinch](TetrahedronFacePinch.md)
