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

**Definition 1.4 (The target in the ordinary radial attachment).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentTarget`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The target maps into the pushout that attaches the original coned cells.

**Definition 1.5 (The target in the radial quotient).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedTarget`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Follow the target map into the attachment by the quotient that collapses the marked spokes.

**Definition 1.6 (The radial cylinder representatives).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialPath`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the marked ordinary cone chart in each summand and then take its image in the spoke quotient.

**Definition 1.7 (One cylinder on the entire wedge).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedConeHomeomorph`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedConeHomeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each cone chart gives a map from a radial cell into the cylinder quotient. These maps agree with the target inclusion on the attaching boundaries and are constant on the spokes. In reverse, the paths in the radial cells agree on the marked points. They descend through the wedge as a map into the compact-open space of paths, giving a jointly continuous cylinder map. The two quotient maps are inverse and identify the target and cylinder representatives pointwise. The construction includes the empty wedge.

**Definition 1.8 (Based equivalence from the ordinary attachment).**

Lean statement: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentEquivalence`

*Formalization.* `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentEquivalence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the spoke collapse with the cylinder homeomorphism. The inverse uses the inverse homeomorphism and the inverse to the spoke collapse. Transport the two point-fixed inverse homotopies along the homeomorphism. The forward map identifies the copies of the original target pointwise.

## References

- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.ReducedCylinder`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.cylinder`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentEquivalence`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialAttachmentTarget`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialPath`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedConeHomeomorph`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.radialReducedTarget`
- Truth anchor: `D5/S3/Geometry/Gluing/ReducedMappingCone.target`
- Dependency: [D5/S3/Geometry/Gluing/CubeSphereWedge](CubeSphereWedge.md)
- Dependency: [D5/S3/Geometry/Gluing/FiniteAttachmentHomotopy](FiniteAttachmentHomotopy.md)
