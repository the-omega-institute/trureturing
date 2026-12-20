# Coverage, collision and quotient topology in a full-turn edge development

## Abstract

Coverage, collision and quotient topology in a full-turn edge development.

**Theorem 1.1 (Positive sector angles summing to 2π cover the angular circle with only seam collisions).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.positive_angle_development`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.positive_angle_development` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n>0 and n positive angles of sum 2π, the cumulative boundaries give closed consecutive sectors covering [0,2π]. Two distinct ordered sectors can share a direction only at adjacent common boundaries or at the closing 0 and 2π seam. The case n=1 has no distinct sectors, and its own endpoints still identify.

**Theorem 1.2 (Exact direction fibers consist of equal angles or the closing endpoints).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For strictly increasing sector bounds with b(0)=0 and b(n)=2π, equal developed directions are equivalent to equal angle representatives or to the pair 0 and 2π in either order. This includes equality within one sector and its possible closing seam.

**Definition 1.3 (The closed angular sector quotient is homeomorphic to the angular circle).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_developed_chart`

*Formalization.* `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_developed_chart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite family of compact closed sectors given by cumulative positive angles of total 2π develops continuously onto the parameterized circle in the plane. Quotient by equality of developed directions gives a homeomorphism onto that circle. The exact angle fibers are as described above. For a spatial edge chart, radius zero collapses all angles at fixed axial coordinate. The actual spatial patches, exact seam and axis fibers, inactive support margins, polar cap thresholds, and saturation in the original carrier quotient still require geometric verification.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_developed_chart`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.angular_fibers`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.positive_angle_development`
