# Simultaneous tetrahedron attachments

## Abstract

The quotient of a finite three-dimensional complex by a subcomplex of its two-skeleton.

**Theorem 1.1 (The boundary faces).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.mem_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.mem_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The boundary of each tetrahedron consists of the nonempty proper subsets of its four vertices. The cell and its boundary use the original vertex labels.

**Theorem 1.2 (A surviving triangular face).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.attaching_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.attaching_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On any three-vertex face outside B, the attaching map agrees with the original triangle chart followed by the two-skeleton quotient map.

**Theorem 1.3 (A collapsed triangular face).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.attaching_collapsed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.attaching_collapsed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the three-vertex face belongs to B, every point on that face maps to the common class of the collapsed subcomplex.

**Theorem 1.4 (The quotient pushout).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.isPushout`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.isPushout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each face of K has at most four vertices and B lies in the two-skeleton. The two-skeleton and the tetrahedron charts form a finite closed cover. Distinct tetrahedra meet only in the two-skeleton, and all collapsed points also lie there. Compatible maps on the quotient two-skeleton and the tetrahedra therefore descend uniquely through the ambient quotient.

**Definition 1.5 (The canonical homeomorphism).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.homeomorph`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.homeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ambient quotient is homeomorphic to the simultaneous attachment of the tetrahedra along their boundaries to the quotient two-skeleton. The homeomorphism intertwines both the base map and the tetrahedron charts.

**Theorem 1.6 (Evaluation on a wedge factor).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.wedge_attaching_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.wedge_attaching_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the two-skeleton quotient is presented by its wedge of triangle spheres, each surviving face uses the corresponding sphere chart and wedge inclusion.

**Theorem 1.7 (Evaluation at the basepoint).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.wedge_attaching_collapsed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.wedge_attaching_collapsed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the wedge presentation, every face belonging to B maps to the wedge basepoint.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.attaching_collapsed`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.attaching_triangle`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.homeomorph`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.isPushout`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.mem_boundary`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.wedge_attaching_collapsed`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient.wedge_attaching_triangle`
- Dependency: [D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy](FiniteAttachmentHomotopy.md)
- Dependency: [D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient](FiniteTwoSkeletonQuotient.md)
