# Marked sets across one cut

## Abstract

A connected induced set through a specified mark can be restricted to the two pieces of a one-vertex separation. Counting the inverse unions links the published one-root identities with a root at any vertex of the trunk.

**Definition 1.1 (Marked connected induced sets).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.MarkedSets`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.MarkedSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each set lies in U, contains the specified marks, and induces a connected graph. The marks may be empty.

**Definition 1.2 (One-vertex separation).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.OneCut`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.OneCut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both sides contain the cut vertex. The cut vertex is their unique common member, and each edge between sides has that vertex as an endpoint.

**Theorem 1.3 (Marked count at a cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.marked_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.marked_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite carrier and a nonempty mark set M contained in the left side, the union count is the left count plus the product of the right rooted excess and the left count with the cut vertex added to M. The two terms correspond to choosing the rooted singleton on the right or a larger rooted set.

**Theorem 1.4 (One marked vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.card_marked_root`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.card_marked_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Requiring the singleton mark a gives exactly the rooted count at a.

**Theorem 1.5 (An induced singleton).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.singleton_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.singleton_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The subgraph induced on a singleton is connected because its sole vertex is reachable from itself.

**Definition 1.6 (The rooted singleton).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.singletonRoot`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.singletonRoot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If the root belongs to the allowed vertex set, the singleton through it is an element of the rooted counting family.

**Theorem 1.7 (A positive rooted count).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.rooted_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.rooted_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finiteness and the rooted singleton give a positive cardinality whenever the root is in the allowed set.

**Theorem 1.8 (Total count at a cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.total_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.total_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri, Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

Let G be a simple graph on a finite vertex type and suppose OneCut G a L R. The connected-set count on L ∪ R plus one equals the sum of the counts on L and R plus the product of their rooted excesses at a. Each excess is its rooted count minus one. The extra one corrects for the cut singleton counted on both sides. Lemma 6(a) in §2.3 gives this identity when the induced graph on L is a connected core and the induced graph on R is a connected rooted piece as in §2.1. Under OneCut alone, restriction and union count sets through a by a product, and sets avoiding a lie on exactly one side. The latter count includes sets in components disjoint from a.

**Theorem 1.9 (Connectivity of a one-cut union).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.connected_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.connected_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a simple graph G with OneCut G a L R, the graph induced on L ∪ R is connected exactly when both induced graphs on L and R are connected. Restriction sends the opposite side of a walk to a. The reverse implication joins the walks through a.

**Definition 1.10 (Transport to the ambient vertex type).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.coreVertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.coreVertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inverse of an isomorphism from an induced subgraph sends the target vertex into the induced carrier. Its underlying vertex is the corresponding ambient vertex.

**Definition 1.11 (Transport of marked induced sets).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.markedCoreEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.markedCoreEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Image and preimage under the induced-core isomorphism give inverse maps on connected sets containing the corresponding marks.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.MarkedSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.OneCut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.card_marked_root`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.connected_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.coreVertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.markedCoreEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.marked_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.rooted_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.singletonRoot`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.singleton_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments.total_count`
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleGraft](CycleGraft.md)
