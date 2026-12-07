# The independent degree-sum witness

## Abstract

A connected graph with no bounded spanning tree has an independent set of small degree sum.

**Theorem 1.1 (The sharp independent-set witness).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (k : \mathbb{N}), 2 \le k \land \operatorname{Connected}\left(G\right) \land \neg(\exists (T : \operatorname{SimpleGraph}\left(V\right)), \operatorname{B}\left(k, T\right)) \longrightarrow (\exists (I : \operatorname{Finset}\left(V\right)), \operatorname{Independent}\left(G, I\right) \land \operatorname{card}\left(I\right) = k+1 \land \sum_{v \in I}\,\left(d_{G}\right)\left(v\right) \le n - 2+\left\lfloor\frac{n - 2}{k}\right\rfloor)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal.exists_independent_degree_sum_le_of_no_bounded_spanning_tree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n be the order of the finite connected simple graph G. Write B(k,T) when T is a tree on V with edges in G and its tree degrees sum to at most k + 2 along each edge. The independent witness measures degrees in G. Natural subtraction truncates at zero. The witness itself forces n at least k + 1.

Choose an admissible partial tree of maximum order p and then minimize its leaf count. A vertex of degree k + 1 forces a saturated star. Rerouting a leaf through a second leaf, or replacing a leaf by an outside vertex adjacent to another leaf, would decrease the number of leaves. The k + 1 star leaves form an independent set whose only ambient neighbor is the center.

In the remaining case all tree degrees are at most k. Subdivision and two-edge exchanges force the old neighbors of an outside vertex to be independent in the tree and give tight neighbors for a Hall matching. The tree-edge count bounds the number of old neighbors by the floor of (p − 1)/k.

A tight edge at the boundary determines k branches. For k = 2 the tree is a path and its endpoints give the leaf estimate. For larger k, choose one leaf per branch. Exchanges at the boundary and across branch stems exclude incidences to slack vertices. If a leaf from another branch is adjacent to a vertex beyond the branch root on the selected path, that vertex's predecessor on the path has degree two. Disjoint groups around tight edges and the surplus in off-path subtrees pay for multiple incidences. If a degree-two endpoint of the tight edge has a multiply occupied branch root, include that endpoint in the path and use the saving at the two endpoints. These estimates give total ambient leaf degree at most p − 1.

The leaves are independent and have no outside neighbors. Adding an outside vertex contributes at most the floor of (p − 1)/k plus n − p − 1. The full independent degree-sum bound is attained by the complete bipartite graph with sides m and (k − 1)m + 2, for m at least k + 1. Its small side supplies at most km edges in any tree with all degrees at most k, while a spanning tree requires km + 1. A tree of this order cannot be a saturated star.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal.exists_independent_degree_sum_le_of_no_bounded_spanning_tree`
- Dependency: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting](AdjacentDegreeIncidenceCounting.md)
