# Elementary collapse of a relative derived cone

## Abstract

Elementary collapse of a relative derived cone

**Theorem 1.1 (The prescribed old supports can be removed by elementary collapses).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse.exists_oldRestriction_exterior_sequence`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse.exists_oldRestriction_exterior_sequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Restrict old supports to any lower set containing the empty face. In decreasing order of old support size and flag size, pair each face with the face obtained by adjoining the exterior label of its old support. Each pair is free when removed, and every pure exterior face survives.

**Theorem 1.2 (The first relative derived cone collapses to its actual apex).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse.exists_relativeDerived_apex_sequence`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse.exists_relativeDerived_apex_sequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

After the first phase, the surviving simplices are chains of exterior labels. The exterior label indexed by the singleton apex is their common cone vertex. A second sequence of free pairs leaves that literal vertex.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse.exists_oldRestriction_exterior_sequence`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse.exists_relativeDerived_apex_sequence`
- Dependency: [D5/S3/Geometry/FiniteRelativeConeCollapse](../../../Geometry/FiniteRelativeConeCollapse.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeFacePartition](RelativeConeFacePartition.md)
