# The reduced mapping cone on a wedge

## Abstract

The reduced mapping cone of an ordinary wedge uses one cylinder on the entire wedge.

**Definition 1.1 (The reduced cylinder quotient).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.ReducedCylinder`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.ReducedCylinder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Attach the height-one end of the cylinder by the given map. Identify the height-zero end and the interval over the marked point with the image of that point.

**Definition 1.2 (The target inclusion).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.target`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include the target as the first summand before taking the quotient.

**Definition 1.3 (The cylinder representatives).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.cylinder`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.cylinder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include the points of the cylinder as the second summand before taking the quotient.

**Definition 1.4 (Strong deformation retract of the source).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.sourceStrongDeformationEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.sourceStrongDeformationEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inclusion of the retract induces a map of reduced cones over the target. At deformation time s, divide the cylinder at height 1 − s/2. Below that height, rescale to the whole cylinder and apply the source deformation at time s. Above it, follow the attaching map applied to the source deformation at time 2(1 − t), where t is cylinder height. The formulas agree along the cut. At time one this motion factors through the smaller cone. On the smaller cone the corresponding homotopy only reschedules cylinder height. Both inverse homotopies fix the target pointwise.

**Definition 1.5 (Point-fixed homotopy of attaching maps).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.attachingHomotopyEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.attachingHomotopyEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Collapse the marked interval in the cylinder on the source. The attaching homotopy descends to this quotient, since it keeps the marked point fixed. Both ends are strong deformation retracts by sliding the interval coordinate toward the chosen end. Their reduced cones therefore compare by based equivalences with the cone of the descended homotopy.

**Definition 1.6 (Based homotopy equivalence of the source).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.sourceHomotopyEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.sourceHomotopyEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A based source endomorphism homotopic to the identity induces a cone equivalence. Its homotopy descends through the reduced cylinder on the source, and the induced map from the cone over that cylinder is a strict left inverse to the inclusion at the identity end. For a based homotopy equivalence and its inverse, the cone maps of both composites are of this form. Their based inverses supply the inverse homotopies for the cone map induced by the source equivalence. The comparison for homotopic attaching maps then gives the result for a triangle that commutes up to point-fixed homotopy.

**Definition 1.7 (The target in the ordinary radial attachment).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentTarget`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The target maps into the pushout that attaches the original coned cells.

**Definition 1.8 (The target in the radial quotient).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedTarget`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Follow the target map into the attachment by the quotient that collapses the marked spokes.

**Definition 1.9 (The radial cylinder representatives).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialPath`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the marked ordinary cone chart in each summand and then take its image in the spoke quotient.

**Definition 1.10 (One cylinder on the entire wedge).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedConeHomeomorph`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedConeHomeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each cone chart gives a map from a radial cell into the cylinder quotient. These maps agree with the target inclusion on the attaching boundaries and are constant on the spokes. In reverse, the paths in the radial cells agree on the marked points. They descend through the wedge as a map into the compact-open space of paths, giving a jointly continuous cylinder map. The two quotient maps are inverse and identify the target and cylinder representatives pointwise. The construction includes the empty wedge.

**Definition 1.11 (Based equivalence from the ordinary attachment).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the spoke collapse with the cylinder homeomorphism. The inverse uses the inverse homeomorphism and the inverse to the spoke collapse. Transport the two point-fixed inverse homotopies along the homeomorphism. The forward map identifies the copies of the original target pointwise.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.ReducedCylinder`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.attachingHomotopyEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.cylinder`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentTarget`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialPath`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedConeHomeomorph`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedTarget`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.sourceHomotopyEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.sourceStrongDeformationEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.target`
- Dependency: [D5/S3/Geometry/Gluing/CubeSphereWedge](CubeSphereWedge.md)
- Dependency: [D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy](FiniteAttachmentHomotopy.md)
