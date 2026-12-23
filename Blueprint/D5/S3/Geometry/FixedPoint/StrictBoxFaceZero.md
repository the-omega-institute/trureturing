# Strict opposite-face zero in a cube

## Abstract

A continuous vector field with strict opposite-face signs has an interior zero.

**Theorem 1.1 (An interior common zero of the coordinate functions).**

Lean statement: `D5/S3/Geometry/FixedPoint/StrictBoxFaceZero.strict_face_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedPoint/StrictBoxFaceZero.strict_face_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the closed n-dimensional unit cube let each coordinate of the real vector field be continuous, strictly positive on the corresponding lower face and strictly negative on the upper face. There is a point at which all coordinates are strictly between zero and one and every component of the field vanishes. A continuous coordinatewise clamp of x+F(x) maps the cube to itself. The cube fixed point follows by retraction from a containing simplex. At that fixed point the strict boundary signs exclude both coordinate endpoints.

## References

- Truth anchor: `D5/S3/Geometry/FixedPoint/StrictBoxFaceZero.strict_face_zero`
- Dependency: [D5/S3/Geometry/Hyperideal/FourCycleExistence](../Hyperideal/FourCycleExistence.md)
