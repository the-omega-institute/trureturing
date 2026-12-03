# Contraction through ambient faces meeting the marks

## Abstract

Contraction through ambient faces meeting the marks

**Theorem 1.1 (Ambient faces meeting the unions give a categorical region).**

Lean statement: `D5/S3/Topology/StableCategory/AmbientMarkGate.categorical_aboveMarks_of_hitting_faces`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AmbientMarkGate.categorical_aboveMarks_of_hitting_faces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Transport the nerve fence through the union map. Intersect each resulting union with the ambient face selected for its component. The intersection is a common lower face and lets that component contract to the selected face.

**Theorem 1.2 (Dominated marks can be deleted after an earlier fence).**

Lean statement: `D5/S3/Topology/StableCategory/AmbientMarkGate.extend_fence_of_dominated`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AmbientMarkGate.extend_fence_of_dominated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

On the current image, adjoin the dominating vertex on each face containing the dominated one, then remove the dominated vertex. Both rows are monotone and the new image uses one fewer permitted vertex.

**Theorem 1.3 (The three-block incidence certificate leaves a cycle).**

Lean statement: `D5/S3/Topology/StableCategory/AmbientMarkGate.three_block_nerve_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AmbientMarkGate.three_block_nerve_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Compute the cofacets on the listed marks. The twelve indicated deletions preserve domination in their successive induced nerves. The reduced nerve has a triangle boundary and isolated marks, with a single ambient facet meeting each of the three remaining cycle marks.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/AmbientMarkGate.categorical_aboveMarks_of_hitting_faces`
- Truth anchor: `D5/S3/Topology/StableCategory/AmbientMarkGate.extend_fence_of_dominated`
- Truth anchor: `D5/S3/Topology/StableCategory/AmbientMarkGate.three_block_nerve_certificate`
- Dependency: [D5/S3/Topology/StableCategory/MarkCofaceNerve](MarkCofaceNerve.md)
