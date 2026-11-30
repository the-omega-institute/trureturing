# Relative cone covers over subdivided bases

## Abstract

Relative cone covers over subdivided bases

**Theorem 1.1 (Nested carriers give a two-cover over every ordinary subdivision of the retained base).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift.two_cover_of_iterated_base_subdivision`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift.two_cover_of_iterated_base_subdivision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Give a face label the red colour when its face meets old red. Use the flag of old carriers over the red intersection as the new carrier. The complementary chain keeps its bound on image-face size after subdivision. Iterate these two constructions, then adjoin the apex to the resulting base.

**Theorem 1.2 (A base subdivision of a simply connected three-complex gives a relative cone two-cover).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift.relative_cone_cover_of_simply_connected_base`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift.relative_cone_cover_of_simply_connected_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

The first base subdivision has four ranks, which split into two graphs. Their nullhomotopies drive the common-depth tetrahedral refinement. The two ambient categorical colours give a lower two-cover after one ordinary subdivision of the resulting relative cone's face poset.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift.relative_cone_cover_of_simply_connected_base`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/SameDepthNestedCarrierLift.two_cover_of_iterated_base_subdivision`
- Dependency: [D5/S3/Topology/BarycentricRealization](../../BarycentricRealization.md)
- Dependency: [D5/S3/Topology/GraphRealization/SimplyConnected](../../GraphRealization/SimplyConnected.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers](RelativeConeNestedCarriers.md)
- Dependency: [D5/S3/Topology/StableCategory/OrderComplexNullhomotopy](../OrderComplexNullhomotopy.md)
