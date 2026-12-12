# Clique padding

## Abstract

Padding a graph so triangle factors become clique factors

**Definition 1.1 (Padded vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.PaddedVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.PaddedVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Padded vertices contain the old vertex set and indexed fresh row vertices.

**Definition 1.2 (Clique-padding graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.cliquePadding`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.cliquePadding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Old adjacency is preserved and every old vertex is adjacent to every fresh vertex. Two fresh vertices are adjacent exactly when their row indices differ.

**Definition 1.3 (Clique factors).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.HasCliqueFactor`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.HasCliqueFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

HasCliqueFactor records a partition into cliques of the target order.

**Theorem 1.4 (Padding cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.card_paddedVertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.card_paddedVertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and 3m old vertices, the (k − 3)m fresh vertices give total order km.

**Theorem 1.5 (Padding reduction).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.cliquePadding_iff_triangleFactor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.cliquePadding_iff_triangleFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and 3m old vertices, a triangle factor extends by giving each triangle one vertex from each fresh row. Conversely, a k-clique factor has m blocks. Each block takes at most one vertex per row, so coverage forces exactly one from every row and leaves a triangle of old vertices in each block.

**Definition 1.6 (Connected padding).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

connectedPadding attaches a fresh clique to every old vertex through its distinguished fresh vertex.

**Theorem 1.7 (Connected-padding cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.card_connectedPaddingVertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.card_connectedPaddingVertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The connected padding adds exactly k fresh vertices.

**Theorem 1.8 (Connectedness after padding).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive fresh clique keeps the padded graph connected.

**Theorem 1.9 (Connected reduction).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding_iff_cliqueFactor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding_iff_cliqueFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 2, any fresh vertex other than zero can share a k-clique only with other fresh vertices. Its block must therefore be the whole fresh clique. Removing that block recovers an old clique factor, and adding it gives the converse.

**Theorem 1.10 (Old-block transport).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.hasCliqueFactor_iff_goodEqual_old`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.hasCliqueFactor_iff_goodEqual_old` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two embedded old vertices have extended distance at most d exactly when the originals are equal or adjacent, transporting blocks along the embedding gives an equivalence between k-clique factors and GoodEqual partitions of its image.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.HasCliqueFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.PaddedVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.card_connectedPaddingVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.card_paddedVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.cliquePadding`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.cliquePadding_iff_triangleFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.connectedPadding_iff_cliqueFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding.hasCliqueFactor_iff_goodEqual_old`
- Dependency: [D5/S3/Combinatorics/Graph/SpecialPartition/Partition](Partition.md)
- Dependency: [D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors](../TriangleFactors/MagyarMartinTriangleFactors.md)
