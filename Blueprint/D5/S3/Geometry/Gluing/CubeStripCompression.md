# Compression in the square

## Abstract

Boundary-relative compression and signed concatenation in the square.

**Theorem 1.1 (Affine rectangle coordinates).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.compressRectangle_apply_of_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/CubeStripCompression.compressRectangle_apply_of_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The compressed map evaluates the original square loop at the normalized coordinates of every point of the rectangle, including its edges.

**Theorem 1.2 (Value on the exterior and edges).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.compressRectangle_eq_base`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/CubeStripCompression.compressRectangle_eq_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Clamping a coordinate on or beyond an edge sends the point to the square boundary, where the loop takes the basepoint value.

**Definition 1.3 (Homotopy relative to the boundary).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.rectangleHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/CubeStripCompression.rectangleHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Linear interpolation moves each edge from the unit square to the prescribed rectangle. Each intermediate width stays positive, and the homotopy fixes the entire square boundary.

**Definition 1.4 (Continuous transverse rescaling).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.rowScaledRectangleHomotopy`

*Formalization.* `D5/S3/Geometry/Gluing/CubeStripCompression.rowScaledRectangleHomotopy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A continuous factor on each row changes the transverse coordinate. Interpolating with the unit factor preserves the value on the square boundary.

**Theorem 1.5 (Straightening triangular coordinates).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.rowScaledRectangle_apply_triangular`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/CubeStripCompression.rowScaledRectangle_apply_triangular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the coordinate map sending (r, v) to (r, r v), reciprocal row scaling makes the endpoint an exact rectangle in (r, v), including the basepoint region.

**Definition 1.6 (Simultaneous motion on disjoint supports).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.disjointMotion`

*Formalization.* `D5/S3/Geometry/Gluing/CubeStripCompression.disjointMotion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When at most one piece takes a non-basepoint value at each time and point, the moving square maps combine into one homotopy fixing the entire boundary.

**Theorem 1.7 (Classes of dyadic strip maps).**

Lean statement: `D5/S3/Geometry/Gluing/CubeStripCompression.stripSubdivision_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/CubeStripCompression.stripSubdivision_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each subdivision splits the current square into its left and right half-cubes. An empty strip contributes the identity. Each patch contributes its original loop class or its inverse according to whether its first coordinate is reflected. The class of the combined map is their product in left-to-right order.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.compressRectangle_apply_of_affine`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.compressRectangle_eq_base`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.disjointMotion`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.rectangleHomotopy`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.rowScaledRectangleHomotopy`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.rowScaledRectangle_apply_triangular`
- Truth anchor: `D5/S3/Geometry/Gluing/CubeStripCompression.stripSubdivision_class`
- Dependency: [D5/S3/Geometry/Gluing/CubeSphereWedge](CubeSphereWedge.md)
