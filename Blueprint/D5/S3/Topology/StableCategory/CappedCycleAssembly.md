# Assembly of categorical supports

## Abstract

Assembly of categorical supports

**Theorem 1.1 (A conical support folds to any contained face).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_to_face`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_to_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Delete vertices to the simplex formed by the target face and the apex. If the apex is outside the target, remove it in the last fold.

**Theorem 1.2 (The remaining capped-cycle support folds to a prescribed face).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.fold_trim_to_face`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.fold_trim_to_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Only the middle cap of a protected triple can retain both tips. One of its retained centres gives a conical support.

**Theorem 1.3 (A missing pivot gives a fence relative to the retained face).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.relative_fence_of_missing_pivot`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.relative_fence_of_missing_pivot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Combine the gap folds preserving both tips with the final collapse to a contained face.

**Theorem 1.4 (Local supported deletions extend across a gluing).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_of_union`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_of_union` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

A deleted vertex is outside the common support, so each supported incident face belongs to the attached complex.

**Theorem 1.5 (Pruning preserves the old sequence of deletions).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_through_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_through_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

After the pruning, every remaining face in the attachment lies in the shared face. This lets the earlier folds continue in the larger complex.

**Theorem 1.6 (Folding attached supports gives a categorical induced support).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.categorical_of_attached_supports`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.categorical_of_attached_supports` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Iterate the relative local folds and contract to the original singleton.

**Theorem 1.7 (An isolated mark occurs only in its singleton nerve face).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.singleton_of_isolatedMark`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.singleton_of_isolatedMark` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Every nerve face is carried by a maximal ambient cofacet, which cannot carry another mark if it carries an isolated one.

**Theorem 1.8 (Unique cofacets allow simultaneous mark deletion).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.exists_simultaneous_mark_deletion`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.exists_simultaneous_mark_deletion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Replace an unhit nonisolated mark by a hit mark in its unique cofacet. A nerve face and its image share a cofacet, and their union gives a fence between them.

**Theorem 1.9 (Categorical supports contract regions with unhit marks of unique cofacet).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleAssembly.categorical_aboveMarks_of_unique_cofacets`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleAssembly.categorical_aboveMarks_of_unique_cofacets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Use the common support on components of surviving hit marks and a singleton support for each isolated unhit mark.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.categorical_aboveMarks_of_unique_cofacets`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.categorical_of_attached_supports`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_of_union`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_through_attachment`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.deletions_to_face`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.exists_simultaneous_mark_deletion`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.fold_trim_to_face`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.relative_fence_of_missing_pivot`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleAssembly.singleton_of_isolatedMark`
- Dependency: [D5/S3/Topology/StableCategory/AmbientMarkSupport](AmbientMarkSupport.md)
- Dependency: [D5/S3/Topology/StableCategory/TwoCentreIntervalFolds](TwoCentreIntervalFolds.md)
