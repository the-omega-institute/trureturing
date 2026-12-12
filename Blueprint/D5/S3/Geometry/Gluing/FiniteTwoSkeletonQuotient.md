# The two-skeleton quotient

## Abstract

A two-skeleton modulo a subcomplex containing its edges and vertices.

**Definition 1.1 (The two-skeleton).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.twoSkeleton`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.twoSkeleton` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep the nonempty faces of cardinality at most three on the original labels.

**Definition 1.2 (The collapsed subspace).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.core`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.core` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Intersect the realization of B with the coordinate realization of the two-skeleton of K.

**Definition 1.3 (Evaluation in the triangle charts).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.EvaluatesOnCharts`

*Formalization.* `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.EvaluatesOnCharts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A point in the core maps to the wedge basepoint. On each triangle outside B, the homeomorphism is the sphere chart followed by the corresponding wedge inclusion. The sphere chart first collapses the triangle boundary, then uses the ambient simplex boundary homeomorphism and reindexes the sphere to three Euclidean coordinates.

**Theorem 1.4 (The finite wedge of triangle spheres).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.exists_homeomorph`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.exists_homeomorph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose K has a vertex and B contains all its edges and vertices. A triangle outside B meets the core exactly on its boundary, since a nonempty barycentric support lies in every face containing the point. Distinct triangles meet only along the core, and the core and surviving triangles cover the two-skeleton. The finite attachment quotient then identifies the collapse with the wedge of standard two-spheres, with one factor for each triangle of K outside B.

**Theorem 1.5 (The vertex criterion).**

Lean statement: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.exists_homeomorph_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.exists_homeomorph_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same edge and vertex containment, the wedge presentation exists exactly when K has a vertex. The quotient is empty if K has no vertices. With vertices and no surviving triangles the quotient is the one-point wedge.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.EvaluatesOnCharts`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.core`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.exists_homeomorph`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.exists_homeomorph_iff`
- Truth anchor: `D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient.twoSkeleton`
- Dependency: [D5/S3/Geometry/CompactWedgeFiniteFactor](../CompactWedgeFiniteFactor.md)
- Dependency: [D5/S3/Geometry/FiniteAttachmentQuotient](../FiniteAttachmentQuotient.md)
- Dependency: [D5/S3/Geometry/FiniteCoordinateTruncation](../FiniteCoordinateTruncation.md)
- Dependency: [D5/S3/Geometry/FiniteSimplexBoundarySphere](../FiniteSimplexBoundarySphere.md)
- Dependency: [D5/S3/Geometry/FiniteVertexCylinder](../FiniteVertexCylinder.md)
