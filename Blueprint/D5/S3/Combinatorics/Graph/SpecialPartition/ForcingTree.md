# Forcing trees

## Abstract

A tree whose branch parts force distance bounds

**Definition 1.1 (Tree vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Vertices are the ell + 1 stem positions and, for each branch index, b path vertices and r extra leaves.

**Definition 1.2 (Stem vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.stem`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.stem` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

stem embeds each stem index as a tree vertex.

**Definition 1.3 (Forcing-tree graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tree`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The stem is a path of length ell. All branches start at its last vertex and run through b path vertices each. The extra leaves attach to the penultimate path vertex.

**Definition 1.4 (Tree root).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.root`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.root` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

root is the first stem position.

**Definition 1.5 (Branch tips).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tip`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tip` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For b ≥ 2, the tip is the last path vertex of the indexed branch.

**Theorem 1.6 (Stem walk bound).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.stem_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.stem_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For i ≤ j, the consecutive stem walk bounds extended distance by j − i.

**Theorem 1.7 (Exact tip-to-root distance).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tip_root_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tip_root_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ≥ 2, every tip is at extended distance ell + b from the root. The path through the junction gives the upper bound and the tip distance labels give the lower bound.

**Theorem 1.8 (Exact distance between distinct tips).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tips_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tips_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ≥ 2, tips of distinct branches are at extended distance 2b. The walk through the junction attains the lower bound from the distance labels.

**Definition 1.9 (Part index).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.partIndex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.partIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

partIndex assigns every tree vertex to its stem branch.

**Definition 1.10 (Tree parts).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

part collects the stem position and its complete branch.

**Theorem 1.11 (Part membership).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.mem_part`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.mem_part` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vertex belongs to part j exactly when its part index is j.

**Theorem 1.12 (Part cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A part has one stem vertex, b branch path vertices and r extra leaves. If 1 + b ≤ k and r = k − b − 1, its size is k.

**Theorem 1.13 (Part diameter).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part_diameter`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part_diameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b ≥ 2, any two vertices of a part have ambient extended distance at most ell + b. Paths from its stem vertex to branch vertices pass through the common junction.

**Theorem 1.14 (Tree order).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 + b ≤ k and r = k − b − 1, the ell + 1 parts of size k give total order (ell + 1)k.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.mem_part`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.order`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.partIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part_diameter`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.part_size`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.root`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.stem`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.stem_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tip`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tip_root_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tips_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.tree`
