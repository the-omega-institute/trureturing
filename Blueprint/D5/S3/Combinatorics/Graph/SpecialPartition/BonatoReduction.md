# Bonato graph reduction

## Abstract

Graph reductions transport triangle factors to special partitions

**Definition 1.1 (Branch length).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.branchLength`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.branchLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The branch length is the natural quotient floor(d/2) plus one.

**Definition 1.2 (Stem length).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.stemLength`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.stemLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The stem length is d minus the branch length in natural arithmetic. For d ≥ 2 these lengths sum to d.

**Definition 1.3 (Additional leaves per branch).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.extraLeaves`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.extraLeaves` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each branch receives k − branchLength(d) − 1 extra leaves, using natural subtraction.

**Definition 1.4 (Forcing gadget vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Gadget`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Gadget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The gadget uses the forcing-tree vertex type with the prescribed stem length, branch length and extra leaf count.

**Definition 1.5 (Attachment reduction vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.AttachedVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.AttachedVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The attached graph retains the core vertices and adds one copy of the non-root gadget vertices per right-hand core vertex. Each gadget root is identified with its core vertex.

**Definition 1.6 (Attachment reduction graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attachedGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attachedGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The reduction graph attaches one forcing tree to each right-hand vertex of the core.

**Definition 1.7 (Embedding the old vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.old`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.old` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The old vertex embedding includes the left summand of the core into the attached graph.

**Theorem 1.8 (Old distance in the attachment).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attached_old_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attached_old_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distances between old vertices remain the distances of the core graph.

**Theorem 1.9 (Attachment cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.card_attachedVertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.card_attachedVertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and d ≤ 2k − 3, each indexed forcing region contributes (stemLength(d) + 1)k vertices in addition to the old vertices.

**Theorem 1.10 (Attachment partition criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.goodEqual_iff_old`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.goodEqual_iff_old` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and 2 ≤ d ≤ 2k − 3, tips in each gadget have distance d to its root, distance greater than d to the exterior, and distance greater than d to each other. Their full blocks exhaust the gadgets. The indexed tree parts supply local GoodEqual partitions for the converse.

**Theorem 1.11 (Connected attachment).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attached_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attached_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 2, each gadget vertex can reach its root, so a connected core gives a connected attached graph.

**Definition 1.12 (Base vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.BaseVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.BaseVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The base vertex type adds k fresh vertices to the clique-padded source vertex type.

**Definition 1.13 (Base reduction graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.base`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.base` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

base combines clique padding with a fresh clique and bridges for the subdivision reduction.

**Definition 1.14 (Base edge indices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Edges`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Edges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The edge indices are increasing adjacent endpoint pairs in a linear order induced from the finite base vertex type.

**Definition 1.15 (Attachment sites).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Sites`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Sites` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A site specifies a base edge and one of its d − 1 interior positions.

**Definition 1.16 (Reduction vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The reduction vertex type combines the base vertices with one forcing-tree region at each subdivision site.

**Definition 1.17 (Subdivision reduction graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

First subdivide every edge of the connected padded base into a chain of length d. Then attach a forcing tree at every interior subdivision vertex.

**Theorem 1.18 (Base cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.base_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.base_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and 3m source vertices, clique padding gives km vertices and connected padding adds k more, for total k(m + 1).

**Theorem 1.19 (Reduction cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.card_vertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.card_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3, 3m source vertices and d ≤ 2k − 3, the order is k(m + 1) plus k times the number of base edges times (d − 1)(stemLength(d) + 1). In particular it is divisible by k.

**Theorem 1.20 (Connected reduction graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and d ≥ 2, connected padding gives a connected base. Uniform subdivision and rooted attachment preserve its connectedness.

**Theorem 1.21 (Reduction distance).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.old_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.old_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 2, the extended distance between embedded base vertices equals d times their extended distance in the base. Subdivision gives the scaling and rooted attachment preserves it.

**Theorem 1.22 (Triangle-to-special equivalence).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.triangle_iff_special`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.triangle_iff_special` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3, 2 ≤ d ≤ 2k − 3 and a source graph of order 3m, a triangle factor exists exactly when the constructed graph is special for k and d. Padding converts triangles to k-cliques. Scaled distances turn base adjacency into the old-block distance criterion, forcing regions handle the interior vertices, and divisibility removes any short block.

**Theorem 1.23 (Reduction at distance one).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.triangle_iff_special_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.triangle_iff_special_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k ≥ 3 and a source graph of order 3m, a triangle factor exists exactly when the connected padded base is special for k and d = 1. On the base, distinct vertices are at extended distance at most one exactly when adjacent, and the base order is divisible by k.

**Theorem 1.24 (Connected base at distance one).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.connected_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.connected_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The padded base is connected for k ≥ 3.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.AttachedVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.BaseVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Gadget`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Sites`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attachedGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attached_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.attached_old_distance`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.base`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.base_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.branchLength`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.card_attachedVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.card_vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.connected_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.extraLeaves`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.goodEqual_iff_old`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.old`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.old_distance`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.stemLength`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.triangle_iff_special`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.triangle_iff_special_one`
- Dependency: [D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding](CliquePadding.md)
- Dependency: [D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree](ForcingTree.md)
- Dependency: [D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment](RootedAttachment.md)
- Dependency: [D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision](UniformSubdivision.md)
- Dependency: [D5/S3/Combinatorics/Graph/TriangleFactors/Basic](../TriangleFactors/Basic.md)
