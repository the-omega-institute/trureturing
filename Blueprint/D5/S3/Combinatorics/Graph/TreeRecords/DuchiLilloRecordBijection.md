# A direct bijection for Duchi et al. Corollary 3.7

## Abstract

Connected acyclic simple graphs on the same labels, rooted at 0, give the two classes in the question. Orienting the tree toward 0 makes the attachment rotations available on these classes.

**Definition 1.1 (Undirected graph of a parent map).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Distinct labels are adjacent if one is the parent of the other. The formal self-parent at 0 contributes no edge.

**Definition 1.2 (Walking to the root).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.rootWalk`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.rootWalk` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Follow successive parents to 0 in the associated graph. The root gives the empty walk, and the height strictly decreases at every step.

**Theorem 1.3 (Connectedness of the associated graph).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The walks to 0 connect any two vertices by following the first walk and reversing the second.

**Theorem 1.4 (Acyclicity and connectedness).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The frozen CayleyParent.rootMapEquiv from RootedCoordinates sends a root-fixing parent map reaching 0 to a tree. Its adjacency agrees with the existing undirected graph because the root fixes itself and nonroot parents strictly decrease height.

**Theorem 1.5 (Uniqueness of the parent map).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Two parent-map trees on the same labels with the same associated graph have the same parent map.

**Definition 1.6 (Equivalence of the tree carriers).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graphEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graphEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every natural n, taking the undirected graph and orienting a graph tree toward 0 are inverse between parent-map trees and connected acyclic graphs on the labels from 0 to n. Package the parent map as CayleyParent.RootMap and use the inverse of CayleyParent.rootMapEquiv; the forward graph is exactly the undirected graph defined above.

**Theorem 1.7 (Vertices along the root walk).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.mem_rootWalk_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.mem_rootWalk_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A label y lies in the support of the walk from x to 0 exactly when y is reached from x by parent iteration.

**Theorem 1.8 (The root walk is a path).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.rootWalk_isPath`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.rootWalk_isPath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every label x the associated walk from x to 0 visits each label at most once.

**Definition 1.9 (Strict ancestry in the graph).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.StrictAncestor`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.StrictAncestor` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A is a strict ancestor of b if a differs from b and occurs on a path from b to 0. In a tree that path is unique.

**Definition 1.10 (Positive records in a graph tree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.Record`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.Record` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

A nonzero graph vertex is a record when it is larger than each strict ancestor.

**Definition 1.11 (Doubly record-covering pairs in a graph tree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.DoublyRecordCovering`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.DoublyRecordCovering` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Both labels are records, the first is smaller, no record intervenes in label order, and the first is a strict ancestor of the second.

**Definition 1.12 (No doubly record-covering pair in a graph tree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.NoPair`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.NoPair` (`✓ std3`).

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

No ordered pair of labels satisfies the graph-tree doubly record-covering predicate.

**Theorem 1.13 (Strict ancestry agrees).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.strictAncestor_graph_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.strictAncestor_graph_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For b distinct from 0, a is a strict ancestor of b in the graph exactly when a is reached from the parent of b in the parent map.

**Theorem 1.14 (Record predicates agree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.record_graph_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.record_graph_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every label and parent-map tree, the graph and parent-map definitions of record agree on the associated graph.

**Theorem 1.15 (Pair predicates agree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.pair_graph_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.pair_graph_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For every two labels and parent-map tree, the two definitions of doubly record-covering agree on the associated graph.

**Theorem 1.16 (The source predicates agree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.noPair_graph_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.noPair_graph_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

The associated graph has no doubly record-covering pair exactly when the parent-map tree has none.

**Theorem 1.17 (The target predicates agree).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.largest_adj_root_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.largest_adj_root_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

On labels from 0 through n + 1, the largest label is adjacent to 0 in the associated graph exactly when its parent is 0.

**Definition 1.18 (The direct graph-tree bijection).**

Lean statement: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.directBijection`

*Formalization.* `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.directBijection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For each positive largest label, orient the source graph toward 0, rotate the attachments left, and take the undirected graph. The inverse orients toward 0, rotates the attachments right, and takes the undirected graph.

**Theorem 1.19 (Existence of the requested bijection).**

$$\forall (m : \mathbb{N}), \operatorname{Nonempty}\left(\operatorname{Equiv}\left(\{H : \{G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left((m+1)+1\right)\right) \mid \operatorname{IsTree}\left(G\right)\} \mid \operatorname{NoPair}\left(\operatorname{val}\left(H\right)\right)\}, \{H : \{G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left((m+1)+1\right)\right) \mid \operatorname{IsTree}\left(G\right)\} \mid \operatorname{Adj}\left(\operatorname{val}\left(H\right), \operatorname{last}\left(m+1\right), 0\right)\}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.result` (`✓ std3`). ∎

*Resolves.* `Problems/duchi-et-al-2026-direct-record-bijection` (proved) by `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"duchi-et-al-2026-direct-record-bijection","declaration_gid":"D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

For each natural m there is an equivalence between the two graph-tree subtypes on labels from 0 through m + 1. The source has no doubly record-covering pair and the target has the largest label adjacent to 0.

**Theorem 1.20 (Equality of the two tree counts).**

$$\forall (m : \mathbb{N}), \operatorname{card}\left(\{H : \{G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left((m+1)+1\right)\right) \mid \operatorname{IsTree}\left(G\right)\} \mid \operatorname{NoPair}\left(\operatorname{val}\left(H\right)\right)\}\right) = \operatorname{card}\left(\{H : \{G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left((m+1)+1\right)\right) \mid \operatorname{IsTree}\left(G\right)\} \mid \operatorname{Adj}\left(\operatorname{val}\left(H\right), \operatorname{last}\left(m+1\right), 0\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.corollary_3_7` (`✓ std3`). ∎

*Citation.* Enrica Duchi, Adrián Lillo, Pablo Puerto, Mercedes Rosas, and Stefan Trandafir (2026). *The genesis sequence, tree records and endofunctions*. DOI: [10.48550/arXiv.2601.07938](https://doi.org/10.48550/arXiv.2601.07938). URL: <https://arxiv.org/abs/2601.07938v1>.

*Commentary.*

Corollary 3.7 gives equal cardinalities for the two graph-tree subtypes on labels from 0 through m + 1. Here the equality follows from the direct bijection.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.DoublyRecordCovering`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.NoPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.Record`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.StrictAncestor`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.corollary_3_7`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.directBijection`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graphEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.graph_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.largest_adj_root_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.mem_rootWalk_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.noPair_graph_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.pair_graph_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.record_graph_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.rootWalk`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.rootWalk_isPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/TreeRecords/DuchiLilloRecordBijection.strictAncestor_graph_iff`
- Dependency: [D5/S3/Combinatorics/Graph/TreeRecords/AttachmentRotation](AttachmentRotation.md)
