# Distinguishing the order of two octant loops

## Abstract

The final tangent rotation distinguishes two orders of octant loops after a short appended reference.

**Theorem 1.1 (Shortest reference in the two-axis and three-axis models).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantLoopOrder.shortest_references`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantLoopOrder.shortest_references` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X, Y and Z be the positive quarter turns about the first, second and third tangent axes. Compare XY and YX up to conjugacy by an orthogonal integer matrix of determinant one. Matrices act on column vectors. An appended reference multiplies on the left in the same unknown frame as the program. The reading is the conjugacy class of the final product.

With no reference or with one of X, its inverse, Y or its inverse, the two products are conjugate. The two-letter reference X inverse times Y inverse gives the identity for YX. For XY it gives the order-three matrix with rows (0, -1, 0), (0, 0, 1) and (-1, 0, 0). Thus the minimum length with the two axes is two. When Z is available, Z(XY) has trace minus one and Z(YX) has trace one. The minimum length with the third axis is one.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantLoopOrder.shortest_references`
