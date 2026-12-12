# Physical Gram volume across projective seams

## Abstract

Physical Gram volume across projective seams

**Theorem 1.1 (Actual projective overlap maps compose whenever the denominators permit).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.project_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.project_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The affine lift fixes mass one. After a linear seam map every coordinate is divided by the same mass. The next normalization cancels the previous denominator exactly, which gives the projective cocycle and the inverse-chart action.

**Theorem 1.2 (Projective seams preserve the complete physical overlap measure).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.map_overlap_volume`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.map_overlap_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fourth-power absolute Jacobian and the squared timelike Gram denominator cancel inside the Euclidean change-of-variables theorem. Applying this to the preimage of an arbitrary Borel test set proves an equality of measures, not just equality of the total overlap mass.

**Theorem 1.3 (Compatible local measures determine one global atlas measure).**

Lean statement: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.glue_measurable_atlas`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.glue_measurable_atlas` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proof refines a countable measurable atlas by assigning each point to its least numbered chart, then sums the corresponding restrictions. Overlap compatibility proves that this measure restricts correctly to every original chart. Uniqueness makes the result independent of the enumeration.

The theorem assumes a measurable atlas and appropriate transition Jacobians. It does not construct the carrier's geometric charts around edge or corner returns and does not settle CFMP.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.glue_measurable_atlas`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.map_overlap_volume`
- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamVolumeTransfer.project_comp`
