# Ordered square charts for the triangle quotient

## Abstract

Ordered square charts for the triangle quotient.

**Definition 1.1 (The ordered triangle chart).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareFace`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareFace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the two displayed barycentric coordinates the diagonal divides the formula into affine pieces, each with determinant one half. The inverse adds the smaller barycentric coordinate to each coordinate.

**Theorem 1.2 (The three original edges).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareFace_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareFace_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A barycentric coordinate vanishes precisely when the square parameter lies on the square boundary.

**Definition 1.3 (The based sphere comparison).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere`

*Formalization.* `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pair homeomorphism descends to the boundary quotient and composes with the existing sphere coordinates.

**Theorem 1.4 (Evaluation through the quotient).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation at a square quotient class is evaluation of the original triangle chart at the corresponding ambient point.

**Theorem 1.5 (The collapsed boundary).**

Lean statement: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere_base`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The homeomorphism sends the square basepoint to the designated triangle sphere basepoint.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareFace`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareFace_boundary`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere_apply`
- Truth anchor: `D5/S3/Geometry/Gluing/OrientedTriangleChart.squareSphere_base`
- Dependency: [D5/S3/Geometry/Gluing/CubeStripCompression](CubeStripCompression.md)
- Dependency: [D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient](FiniteTwoSkeletonQuotient.md)
