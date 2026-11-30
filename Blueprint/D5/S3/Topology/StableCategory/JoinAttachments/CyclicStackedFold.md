# Contiguity of folds in cyclic windows

## Abstract

Contiguity of folds in cyclic windows

**Theorem 1.1 (Small supports fold within their original windows).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold.fold_in_windows`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold.fold_in_windows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Change one source vertex at a time. Each comparison adds at most one vertex, and the union still fits the same window.

**Theorem 1.2 (Nested carriers contract a folded subcone).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold.categorical_folded_subcone`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold.categorical_folded_subcone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

Pull the nested carrier at the image of a vertex back along the fold and apply the embedded subcone criterion.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold.categorical_folded_subcone`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedFold.fold_in_windows`
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows](CyclicStackedWindows.md)
- Dependency: [D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeNestedCarriers](RelativeConeNestedCarriers.md)
