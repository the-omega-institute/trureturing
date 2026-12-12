# Homotopy invariance of the reduced cylinder

## Abstract

Point-fixed source and target equivalences preserve the reduced cylinder.

**Definition 1.1 (The reduced cylinder quotient).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.ReducedCylinder`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.ReducedCylinder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Attach the height-one end of the cylinder by the given map. Identify the height-zero end and the interval over the marked point with the image of that point.

**Definition 1.2 (The target inclusion).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.target`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include the target as the first summand before taking the quotient.

**Definition 1.3 (The cylinder representatives).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.cylinder`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.cylinder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include the points of the cylinder as the second summand before taking the quotient.

**Definition 1.4 (Strong deformation retract of the source).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.sourceStrongDeformationEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.sourceStrongDeformationEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inclusion of the retract induces a map of reduced cones over the target. At deformation time s, divide the cylinder at height 1 − s/2. Below that height, rescale to the whole cylinder and apply the source deformation at time s. Above it, follow the attaching map applied to the source deformation at time 2(1 − t), where t is cylinder height. The formulas agree along the cut. At time one this motion factors through the smaller cone. On the smaller cone the corresponding homotopy only reschedules cylinder height. Both inverse homotopies fix the target pointwise.

**Definition 1.5 (Point-fixed homotopy of attaching maps).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.attachingHomotopyEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.attachingHomotopyEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Collapse the marked interval in the cylinder on the source. The attaching homotopy descends to this quotient, since it keeps the marked point fixed. Both ends are strong deformation retracts by sliding the interval coordinate toward the chosen end. Their reduced cones therefore compare by based equivalences with the cone of the descended homotopy.

**Definition 1.6 (Based homotopy equivalence of the source).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.sourceHomotopyEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.sourceHomotopyEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A based source endomorphism homotopic to the identity induces a cone equivalence. Its homotopy descends through the reduced cylinder on the source, and the induced map from the cone over that cylinder is a strict left inverse to the inclusion at the identity end. For a based homotopy equivalence and its inverse, the cone maps of both composites are of this form. Their based inverses supply the inverse homotopies for the cone map induced by the source equivalence. The comparison for homotopic attaching maps then gives the result for a triangle that commutes up to point-fixed homotopy.

**Definition 1.7 (Postcomposition on the target).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.targetMap`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.targetMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the target map on the target summand and keep the cylinder representatives at their original heights.

**Definition 1.8 (Based homotopy equivalence of the target).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedCylinder.targetHomotopyEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedCylinder.targetHomotopyEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a point-fixed homotopy from the identity of the target to an endomorphism, move the target by the homotopy while shrinking the collar that compares the attaching maps. At the last time the collar disappears and the map is the strict postcomposition map. For a target equivalence with a based inverse, apply this construction to both sequential composites. Their based homotopy inverses give two point-fixed inverse homotopies for the strict cone map.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.ReducedCylinder`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.attachingHomotopyEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.cylinder`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.sourceHomotopyEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.sourceStrongDeformationEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.target`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.targetHomotopyEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedCylinder.targetMap`
- Dependency: [D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy](FiniteAttachmentHomotopy.md)
