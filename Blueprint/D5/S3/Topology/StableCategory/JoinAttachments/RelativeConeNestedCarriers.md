# Nested carriers in a relative derived cone

## Abstract

Nested carriers in a relative derived cone

**Theorem 1.1 (Nested carriers for one colour and a graph factor for the other give a stable two-cover).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_nested_carriers`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_nested_carriers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Enlarge each exterior carrier to the union of its nested old faces. Move the old vertices to their carrier labels in decreasing carrier size. The resulting exterior flag can adjoin the cone apex.

**Theorem 1.2 (Separate sections on the two colours transport a stable two-cover certificate).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_nested_carriers_of_projection`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_nested_carriers_of_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Pull each chain back along its own colour section and project its images. Direct image preserves nested carriers and cannot increase the size of a graph face.

**Theorem 1.3 (Nested carriers for both colours give a two-cover after one subdivision).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_both_nested_carriers`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_both_nested_carriers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

For each induced old colour, a contiguity chain moves its inclusion to a vertex map that selects from nested retained faces. Trim exterior supports to each old colour in increasing carrier size. The old vertices stay fixed during the trim. Apply the nested-carrier contraction on each projected region and take the resulting two lower sets.

**Theorem 1.4 (Nested carriers give a categorical embedded subcone).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.embedded_subcone_categorical`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.embedded_subcone_categorical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

The source is the literal relative cone of a subcomplex. Interpret its exterior supports as faces of that subcomplex and lift the old contiguity chain. The nested carriers then let the image move to the ambient cone apex.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.embedded_subcone_categorical`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_both_nested_carriers`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_nested_carriers`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers.two_cover_of_relative_cone_nested_carriers_of_projection`
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer](RelativeConeGraphTransfer.md)
