# Disjoint blocks and row selection

## Abstract

A disjoint-block boundary criterion for selecting rows of a finite graph.

**Definition 1.1 (Allowed row positions).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (v : V), \operatorname{closedRow}\left(G, v\right) = \operatorname{insert}\left(v, \operatorname{neighborFinset}\left(G, v\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.closedRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The closed neighborhood of a vertex consists of the vertex and its neighbors. It is the set of positions permitted in that row of a matrix with the graph pattern.

**Definition 1.2 (Closed neighborhood of a set).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (s : \operatorname{Finset}\left(V\right)), \operatorname{closedRows}\left(G, s\right) = \operatorname{Finset.biUnion}\left(s, \operatorname{closedRow}\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.closedRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The closed neighborhood of a vertex set is the union of the closed neighborhoods of its members.

**Definition 1.3 (Admissible row set).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (k : \mathbb{N}), \forall (I : \operatorname{Finset}\left(V\right)), \operatorname{AdmissibleRows}\left(G, k, I\right) \Leftrightarrow (\forall (J : \operatorname{Finset}\left(V\right)), J \subseteq I \Rightarrow \left(\operatorname{Finset.Nonempty}\left(J\right) \Rightarrow k + \operatorname{Finset.card}\left(J\right) \le \operatorname{Finset.card}\left(\operatorname{closedRows}\left(G, J\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.AdmissibleRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A row set is admissible at k if each nonempty subset J has at least k plus the size of J vertices in its closed neighborhood.

**Definition 1.4 (Disjoint-block inequalities).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (k : \mathbb{N}), \operatorname{BlockInequalities}\left(G, k\right) \Leftrightarrow (\forall (blocks : \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right)), \operatorname{Set.PairwiseDisjoint}\left((blocks : \operatorname{Set}\left(\operatorname{Finset}\left(V\right)\right)), id\right) \Rightarrow \left((\forall (B : \operatorname{Finset}\left(V\right)), B \in blocks \Rightarrow \operatorname{Finset.Nonempty}\left(B\right)) \Rightarrow \left(2 \le \operatorname{Finset.card}\left(blocks\right) \Rightarrow k \cdot \left(\operatorname{Finset.card}\left(blocks\right) - 1\right) \le \sum_{B \in blocks} (\operatorname{Finset.card}\left(\operatorname{closedRows}\left(G, B\right)\right) - \operatorname{Finset.card}\left(B\right))\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.BlockInequalities` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every family of t pairwise disjoint nonempty vertex sets with t at least two, the sum of their boundary sizes is at least k(t−1). The boundary size of a block is its closed neighborhood size minus its own size.

**Theorem 1.5 (Equivalence under the global degree bound).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (k : \mathbb{N}), (\forall (v : V), k \le \operatorname{degree}\left(G, v\right)) \Rightarrow \left(\operatorname{BlockInequalities}\left(G, k\right) \Leftrightarrow (\exists (I : \operatorname{Finset}\left(V\right)), \operatorname{Finset.card}\left(I\right) = \operatorname{Fintype.card}\left(V\right) - k \land \operatorname{AdmissibleRows}\left(G, k, I\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.block_inequalities_iff_admissible_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a finite simple graph on n vertices and let k be a natural number no greater than the degree of every vertex. The two conditions in the display are equivalent.

Given an admissible row set, each block's boundary plus the number of its unselected vertices is at least k. For a block meeting the selection, apply the neighborhood surplus to the intersection. Otherwise apply the degree bound to one vertex of the block. Summing over the disjoint blocks charges at most k unselected vertices.

Conversely, choose a largest admissible row set. A tight nonempty subset has neighborhood size equal to its size plus k. Neighborhood submodularity forces intersecting tight sets to have tight union, so maximal tight sets are pairwise disjoint. An unselected vertex cannot be added. Its singleton meets the degree bound, so a violated neighborhood inequality must expose a nonempty tight subset whose neighborhood already contains that vertex's closed neighborhood.

Assign each unselected vertex to one such maximal tight set and enlarge each set by its assigned vertices. The blocks stay disjoint and their neighborhoods stay fixed. Each boundary becomes k minus the number assigned to that block. The block inequality therefore bounds the total unselected count by k. For zero or one block the same bound follows from the nonnegative boundaries.

**Theorem 1.6 (Size of a closed row).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), [\operatorname{DecidableRel}\left(G.Adj\right)], \forall (v : V), \operatorname{Finset.card}\left(\operatorname{closedRow}\left(G, v\right)\right) = \operatorname{degree}\left(G, v\right) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.closedRow_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The closed row contains the neighbors and one additional position for the diagonal.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.AdmissibleRows`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.BlockInequalities`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.block_inequalities_iff_admissible_rows`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.closedRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.closedRow_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.closedRows`
