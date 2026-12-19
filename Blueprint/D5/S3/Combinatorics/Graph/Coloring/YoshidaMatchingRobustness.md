# A residual matching bound on fourteen vertices

## Abstract

A monochromatic five-edge matching survives deletions of maximum degree two on fourteen vertices.

**Theorem 1.1 (A subgraph matching realizes a labeled matching).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.copy_of_matching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.copy_of_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a matching subgraph of a finite simple graph has at least k edges, the host contains a copy of the graph of k disjoint edges. Choose k distinct matching edges and label their endpoints. The matching property prevents distinct edges from sharing an endpoint.

**Theorem 1.2 (A five-edge matching in one of the remaining colors).**

$$\forall R \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(14\right)\right),\; \forall D \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(14\right)\right),\; \left(\forall v \in \operatorname{Fin}\left(14\right),\; \operatorname{ncard}\left(\operatorname{neighborSet}\left(D, v\right)\right) \le 2\right) \Rightarrow \left(\exists b \in Bool,\; \operatorname{IsContained}\left(\operatorname{matchingGraph}\left(5\right), \operatorname{availableColor}\left(R, D, b\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.fiveMatching_after_degree_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the remaining red graph has no five-edge matching. The tight Tutte deletion set has size at most four. Outside it, the number of odd components is at least six plus the deletion size. Any available edge across components is blue. If every component leaves at least seven vertices outside it, the residual blue graph has minimum degree at least five and order at least ten. Applying the tight odd-component count to blue rules out a maximum matching of size at most four. If one component leaves fewer than seven vertices outside it, the odd-component bound gives at least seven vertices in it and at least five outside it. Five outside vertices can then choose distinct blue neighbors in that component.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.copy_of_matching`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.fiveMatching_after_degree_two`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/WellHuedTutteExposure](WellHuedTutteExposure.md)
