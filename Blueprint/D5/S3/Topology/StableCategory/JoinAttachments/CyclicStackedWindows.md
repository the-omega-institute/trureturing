# Faces of the original cyclic stacked complexes

## Abstract

Faces of the original cyclic stacked complexes

**Theorem 1.1 (Short windows support all small faces).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.face_of_small_window`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.face_of_small_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

A nonempty support with at most D minus one vertices lies in a facet if it fits in a window of span D. When the support contains the entire interior of the window, advance the window and omit its former right endpoint.

**Theorem 1.2 (A face has a rightmost vertex independent of its containing window).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.face_existsUnique_rightmost`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.face_existsUnique_rightmost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

If the cycle size exceeds twice the window span, the short clockwise distances order a face consistently across its containing windows. This makes the rightmost choice used in the complement rows well-defined.

**Theorem 1.3 (Every original vertex is undominated).**

Lean statement: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.old_vertex_undominated`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.old_vertex_undominated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Categorical covers of relative derived cones*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026relativeconecovers.md>.

*Commentary.*

The two windows extending in opposite directions from a vertex intersect only at that vertex. The endpoint facets in those windows witness the absence of domination.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.face_existsUnique_rightmost`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.face_of_small_window`
- Truth anchor: `D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows.old_vertex_undominated`
