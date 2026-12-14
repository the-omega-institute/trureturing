# Copies of the octagon with pendant leaves

## Abstract

Copy criteria for an octagon with all pendant leaves attached to one vertex.

**Theorem 1.1 (Attaching leaves to an octagon).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.copy_of_external_neighbors`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.copy_of_external_neighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a vertex of an octagon in a finite graph has at least k neighbors outside the octagon, those neighbors supply k distinct pendant leaves at that vertex.

**Theorem 1.2 (Closing a seven-vertex path).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.copy_of_seven_path`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.copy_of_seven_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vertex outside a seven-vertex path closes it into an octagon when it is adjacent to both ends. If the vertex has at least k neighbors outside the path, they supply k distinct pendant leaves.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.copy_of_external_neighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/OctagonPendant.copy_of_seven_path`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness](../YoshidaMatchingRobustness.md)
