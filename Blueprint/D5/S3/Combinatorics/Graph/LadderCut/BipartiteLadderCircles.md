# Three-vertex cuts in circular and Möbius ladders

## Abstract

The bipartite codimension-three ladder cut complex has the homotopy type of two circles.

**Definition 1.1 (The two labeled cycles realize two circles).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.cyclesHomeomorph`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.cyclesHomeomorph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On an edge from column i to its cyclic successor, assign coordinates 1 minus t and t at the two endpoints. The two copies carry different color labels. Consecutive interval endpoints glue at precisely their shared vertex. After endpoint normalization, each positive starting coordinate belongs to the other edge in any coincident pair. This forces equal colors and equal starting columns, since the cyclic successor has no orbit of length two. The map is a continuous bijection from the compact disjoint sum of the glued intervals to the Hausdorff realization.

**Theorem 1.2 (The bipartite codimension-three branch of Question 9.2).**

$$\forall n \in Nat,\; \forall s \in Bool,\; \left(5 \le n \land \operatorname{Allowed}\left(n, s\right)\right) \Rightarrow \operatorname{Nonempty}\left(\operatorname{HomotopyEquiv}\left(\operatorname{Realization}\left(\operatorname{SourceCut}\left(n, s\right)\right), \operatorname{Sum}\left(Circle, Circle\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.result` (`✓ std3`). ∎

*Resolves.* `Problems/agarwal-et-al-2026-bipartite-ladder-cuts` (proved) by `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"agarwal-et-al-2026-bipartite-ladder-cuts","declaration_gid":"D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Anshu Agarwal; Biplab Basak; Utkarsh Dubey; Debolina Ghosh (2026). *The k-cut complexes of circular and Möbius ladders*. DOI: [10.48550/arXiv.2612.16996](https://doi.org/10.48550/arXiv.2612.16996). URL: <https://arxiv.org/abs/2612.16996v1>.

*Commentary.*

Let n be at least five. The circular seam is allowed at even n and the Möbius seam at odd n. A face of the cut complex is a nonempty subset of a triple of deleted vertices whose surviving induced graph is disconnected. The graph has 2n vertices, so the surviving set has size 2n minus 3.

A full surviving column has its rung and a singleton column is connected. An empty column leaves a connected run because deletion of the two vertices there leaves at most one further deletion. If all columns survive, two missing rail transitions must share a column. Otherwise they require four distinct deletions. The surviving vertex in the shared column is isolated, so the deleted triple is its complete neighborhood.

Each neighborhood triangle has a free edge joining its two rail neighbors. Removing these pairs leaves exactly the edges from each column to its successor in the same bipartition color. The successor visits each column once before returning. Relabeling between rows and colors and composing the elementary deformations with the cycle homeomorphism yields a homotopy equivalence of the original cut realization with two circles.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.cyclesHomeomorph`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.result`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse](BipartiteLadderCollapse.md)
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows](BipartiteLadderRows.md)
