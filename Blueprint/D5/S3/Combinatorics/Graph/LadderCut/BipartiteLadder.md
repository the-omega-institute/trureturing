# Three-vertex deletions in bipartition coordinates

## Abstract

The codimension-three cut complex of the bipartite ladder equals its neighborhood complex for n ≥ 5.

**Definition 1.1 (Columns and colors).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A vertex is a column in Fin n together with one of two bipartition colors.

**Definition 1.2 (Cyclic successor).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add one to the column modulo n.

**Definition 1.3 (Cyclic predecessor).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract one from the column modulo n.

**Lemma 1.4 (Successor of the predecessor).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{next}\left(\operatorname{prev}\left(i\right)\right) = i$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next_prev` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking the predecessor and then the successor returns the original column.

**Lemma 1.5 (Index of the successor).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{val}\left(\operatorname{next}\left(i\right)\right) = \operatorname{val}\left(i\right) + 1 \lor \left(\operatorname{val}\left(\operatorname{next}\left(i\right)\right) = 0 \land \operatorname{val}\left(i\right) + 1 = n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The successor index is one larger, or it is zero when the current index is n minus one.

**Lemma 1.6 (Index of the predecessor).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{val}\left(\operatorname{prev}\left(i\right)\right) + 1 = \operatorname{val}\left(i\right) \lor \left(\operatorname{val}\left(i\right) = 0 \land \operatorname{val}\left(\operatorname{prev}\left(i\right)\right) + 1 = n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The predecessor index is one smaller, or it is n minus one when the current index is zero.

**Lemma 1.7 (Distinct successor).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], 2 \le n \Rightarrow \left(\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{next}\left(i\right) \ne i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 2 the successor differs from its column.

**Lemma 1.8 (Distinct predecessor).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], 2 \le n \Rightarrow \left(\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{prev}\left(i\right) \ne i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 2 the predecessor differs from its column.

**Lemma 1.9 (Distinct rail-neighbor columns).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], 3 \le n \Rightarrow \left(\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{prev}\left(i\right) \ne \operatorname{next}\left(i\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev_ne_next` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 3 the predecessor and successor of a column are distinct.

**Definition 1.10 (Ladder adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An edge changes color. Its columns agree for a rung or are cyclic neighbors for a rail edge.

**Definition 1.11 (Pair of rail neighbors).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.railPair`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.railPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The endpoints are in the predecessor and successor columns, both with the opposite color.

**Definition 1.12 (Neighborhood triangle).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.triangle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.triangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Insert the rung neighbor into the pair of rail neighbors.

**Lemma 1.13 (Neighborhood membership).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], \forall u \in \operatorname{Vertex}\left(n\right),\; \forall v \in \operatorname{Vertex}\left(n\right),\; \operatorname{mem}\left(u, \operatorname{triangle}\left(v\right)\right) \Leftrightarrow \operatorname{Adj}\left(\operatorname{graph}\left(n\right), v, u\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.mem_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in the triangle is equivalent to adjacency to its center.

**Lemma 1.14 (Rung neighbor outside the rail pair).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], 3 \le n \Rightarrow \left(\forall v \in \operatorname{Vertex}\left(n\right),\; \operatorname{notMem}\left(\operatorname{pair}\left(\operatorname{fst}\left(v\right), \operatorname{not}\left(\operatorname{snd}\left(v\right)\right)\right), \operatorname{railPair}\left(v\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.apex_notMem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 3 the rung neighbor stays in the center column, which differs from both rail-neighbor columns.

**Definition 1.15 (Literal three-vertex deletion complex).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.tripleCut`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.tripleCut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A face is a nonempty subset of a three-element set of deleted vertices for which the induced graph on survivors is disconnected.

**Definition 1.16 (Cut complex of the color-labeled ladder).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.cutComplex`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.cutComplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the three-vertex deletion construction to the graph in bipartition coordinates.

**Definition 1.17 (Complex generated by neighborhood triangles).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.neighborhoodComplex`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.neighborhoodComplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A face is a nonempty subset of the neighborhood of some vertex.

**Theorem 1.18 (The cut and neighborhood complexes coincide).**

$$\forall n \in Nat,\; [\operatorname{NeZero}\left(n\right)], 5 \le n \Rightarrow \operatorname{cutComplex}\left(n\right) = \operatorname{neighborhoodComplex}\left(n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.cut_eq_neighborhood` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 5, removing a full neighborhood isolates its center with another survivor remaining. Conversely, an empty column leaves a connected run. With all columns occupied, disconnection requires at least two broken transitions. Disjoint broken transitions would require four deletions. Two sharing a column isolate a surviving vertex there, so all three deletions form its neighborhood.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.apex_notMem`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.cutComplex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.cut_eq_neighborhood`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.mem_triangle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.neighborhoodComplex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next_index`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next_ne`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.next_prev`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev_index`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev_ne`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.prev_ne_next`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.railPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.triangle`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder.tripleCut`
