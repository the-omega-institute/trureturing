# Removable matchings in complete joins

## Abstract

An exact criterion for removing a matching from a complete join while preserving vertex connectivity.

Let k ≥ 2 and let G = H ∨ T be a complete join with r = k − 1 hubs in T. Assume G is k-connected, has minimum degree at least k + 1, and has order at least 2k + 2. Deleting the r hubs leaves H connected. Subtracting the r cross neighbors of each vertex of H gives minimum degree at least two in H, and |V(H)| ≥ 2k + 2 − r = r + 4. By handshaking, twice the edge count equals the sum of the degrees, so |E(H)| ≥ |V(H)| + 1 holds exactly when some vertex of H has degree above two. Since H is connected, the all-degree-two case is exactly a cycle. The criterion gives a k-removable (k + 1)-matching for every other H, verifying the complete-join case of Conjecture 5.4 with the cycle obstruction of Observation 5.3. The general criterion includes r = 0, outside the paper's scope. For k = 3, T may be edgeless or contain its one possible edge. [Hwang–Kim, arXiv:2609.06918v2, §5.2, p. 12](https://arxiv.org/pdf/2609.06918v2#page=12).

**Definition 1.1 (Complete join).**

Lean statement: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.completeJoin`

*Formalization.* `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.completeJoin` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the disjoint sum of the two graphs and add every cross edge. The two induced factor graphs retain their original edges.

**Definition 1.2 (Removable matching).**

Lean statement: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.IsRemovableMatching`

*Formalization.* `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.IsRemovableMatching` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The chosen finite set consists of pairwise vertex-disjoint graph edges and has the required size. After removing those edges, the induced graph on the remaining vertices is connected for every set of deleted vertices within the budget.

**Definition 1.3 (Vertices of degree at least two).**

Lean statement: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.degreeTwoVertices`

*Formalization.* `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.degreeTwoVertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter the finite vertex type by degree at least two in the original graph.

**Theorem 1.4 (Exact criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.exists_removable_matching_completeJoin_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.exists_removable_matching_completeJoin_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be a finite simple graph on V and T any simple graph on Fin r. Their complete join on V ⊕ Fin r has a removable matching of size r + 2 with vertex-deletion budget r if and only if H is connected, H has at least |V| + 1 edges, and at least r + 4 vertices have degree at least two in H.

For necessity, at most r matching edges meet a hub. Deleting all hubs therefore leaves H with at least two edges removed and still connected. At least r + 4 matched endpoints lie in H. Each needs at least r + 1 neighbors after its matching edge is removed, since deleting a smaller neighborhood would isolate it alongside another survivor. Its original neighbors in H thus number at least two.

For sufficiency, choose two edges outside a spanning tree of H. If they meet, root the tree at the shared endpoint and exchange the parent edge of the nearer endpoint with its edge to the root. The removed parent edge and the other edge outside the tree are disjoint. Pair each hub with a different degree-at-least-two vertex outside the four endpoints to obtain the rest of the matching. With all hubs deleted, the interior remains connected. With one surviving hub, at most one interior vertex is deleted, and the hub's omitted neighbor can reach it through another interior vertex. With at least two surviving hubs, any two share an interior neighbor, and every surviving interior vertex reaches a hub. [Complete-join criterion and proof](https://github.com/the-omega-institute/trureturing/issues/43731#issuecomment-7654662699).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.IsRemovableMatching`
- Truth anchor: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.completeJoin`
- Truth anchor: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.degreeTwoVertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/RemovableMatching/CompleteJoin.exists_removable_matching_completeJoin_iff`
