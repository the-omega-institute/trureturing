# Ordered ideal null rays and the axial return obstruction

## Abstract

Ordered ideal null rays and the axial return obstruction.

**Theorem 1.1 (Reciprocal null scale is an axial rapidity translation).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.seam_axial_translation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.seam_axial_translation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the split light-cone Lorentz form used here, suppose the isometry maps the two ordered null basis vectors to positive multiples with coefficients a,b. The scales satisfy ab=1 and multiply the respective null coordinates. For points with both null coordinates positive, the axial function (log p₊−log p₋)/2 changes by log a.

**Theorem 1.2 (Actual ordered null-scale compositions multiply the measured factors).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_seam_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_seam_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each listed seam is a map preserving the split Lorentz bilinear form and both ordered ideal rays with measured positive scales. The forward composite multiplies each null coordinate by the product of its own scales. The normal-block behavior remains a separate geometric datum.

**Theorem 1.3 (One nonzero measured null coordinate returns exactly when the ordered scale product is one).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_cycle_level_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_cycle_level_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a list of ordered-null-ray seams and a point with nonzero first null coordinate, the composite returns that coordinate exactly when the product of the first positive scales is one.

**Theorem 1.4 (Four positive quarter rotations can close normally while carrying axial boost).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.four_quarter_turn_counterexample`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.four_quarter_turn_counterexample` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the explicit isometry (p₊,p₋,x,y)↦(2p₊,p₋/2,−y,x), four iterations fix the normal coordinates for every point and multiply the first null coordinate by 16. In particular the first coordinate of (1,1,0,0) does not return to one. This proves the local obstruction at an ideal edge; identifying its actual axial scale for a geometric carrier remains a separate task.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_cycle_level_iff`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.actual_seam_cycle`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.four_quarter_turn_counterexample`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.seam_axial_translation`
