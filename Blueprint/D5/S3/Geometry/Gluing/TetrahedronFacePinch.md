# The four-face pinch of the actual tetrahedron boundary

## Abstract

The four-face pinch of the actual tetrahedron boundary.

**Definition 1.1 (Pinching the edges).**

Lean statement: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.pinch`

*Formalization.* `D5/S3/Geometry/Gluing/TetrahedronFacePinch.pinch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four original triangular charts cover the boundary. On intersections the square quotients agree at the basepoint, so the maps descend along the finite compact cover.

**Theorem 1.2 (Evaluation on one face).**

Lean statement: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.pinch_apply_face`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/TetrahedronFacePinch.pinch_apply_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An ordered triangle chart followed by the pinch evaluates the square quotient in its own wedge summand.

**Theorem 1.3 (Factorization of the attaching map).**

Lean statement: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.attaching_eq_pinch`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/TetrahedronFacePinch.attaching_eq_pinch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The transported attaching map equals the pinch followed by the map that retains surviving triangle charts and sends collapsed faces to the basepoint.

**Theorem 1.4 (Square loops on the original faces).**

Lean statement: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.faceLoop_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/TetrahedronFacePinch.faceLoop_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pulling the attaching map back along an ordered closed face chart gives the square loop used in the strip subdivision.

**Theorem 1.5 (The alternating strip class).**

Lean statement: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.fourFaceStrips_class`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/TetrahedronFacePinch.fourFaceStrips_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four strip patches use the order induced by deleting a tetrahedron vertex. Reflection of coordinate zero on the odd patches gives the alternating product of the four face classes.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.attaching_eq_pinch`
- Truth anchor: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.faceLoop_apply`
- Truth anchor: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.fourFaceStrips_class`
- Truth anchor: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.pinch`
- Truth anchor: `D5/S3/Geometry/Gluing/TetrahedronFacePinch.pinch_apply_face`
- Dependency: [D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient](FiniteThreeSkeletonQuotient.md)
- Dependency: [D5/S3/Geometry/Gluing/OrientedTriangleChart](OrientedTriangleChart.md)
