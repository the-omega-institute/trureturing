# Small faces and anchor cycles

## Abstract

Small faces and anchor cycles

**Theorem 1.1 (The small-face complex folds into the anchor cycle).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes.fold_small`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes.fold_small` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

The faces of the small-face complex meet at most two consecutive blocks in a window. Folding sends each vertex to its block anchor.

**Theorem 1.2 (Consecutive anchors form a subcomplex of the original base).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes.anchorCycle_le`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes.anchorCycle_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Each anchor edge fits in a facet window by the bound on consecutive widths.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes.anchorCycle_le`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes.fold_small`
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockProfile](CyclicStackedBlockProfile.md)
