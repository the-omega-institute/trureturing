# Connectivity and girth of expanded flag graphs

## Abstract

For a finite symmetric 2-(v,k,1) design with k ≥ 3 and clone count K ≥ 1, the expanded flag graph has vertex connectivity k, edge connectivity min(k+K−1,k(k−1)), and girth three.

**Theorem 1.1 (Girth from a block triangle).**

$$\begin{aligned}&\forall (P : \operatorname{Type} u) (B : \operatorname{Type} v) (I : P \to \left(B \to \operatorname{Prop}\right)) (K : \mathbb{N})\\&(b : B) (p q r : P),\\&\left(\operatorname{I}\left(p, b\right)\right) \Rightarrow\\&\left(\operatorname{I}\left(q, b\right)\right) \Rightarrow\\&\left(\operatorname{I}\left(r, b\right)\right) \Rightarrow\\&\left(p \neq q\right) \Rightarrow\\&\left(p \neq r\right) \Rightarrow\\&\left(q \neq r\right) \Rightarrow\\&\operatorname{girth}\left(\operatorname{graph}\left(I, K\right)\right) = 3\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Three distinct points in a block supply three distinct flags with the same block coordinate. They form a cycle of length three. Every cycle in a simple graph has length at least three. This argument applies for every clone count K, including zero.

**Theorem 1.2 (The point pencil gives a minimum vertex cut).**

$$\begin{aligned}&\forall (P : \operatorname{Type} u) (B : \operatorname{Type} v) (I : P \to \left(B \to \operatorname{Prop}\right)) (K k : \mathbb{N})\\&[\operatorname{Fintype}\left(P\right)] [\operatorname{Finite}\left(B\right)] [\operatorname{Nontrivial}\left(P\right)] [\operatorname{DecidableEq}\left(\operatorname{Vertex}\left(I, K\right)\right)],\\&\left(\operatorname{UniqueJoiningBlock}\left(I\right)\right) \Rightarrow\\&\left(\forall b, c : B, b \neq c \Rightarrow \exists r : P, \operatorname{I}\left(r, b\right) \land \operatorname{I}\left(r, c\right)\right) \Rightarrow\\&\left(\forall p : P, \operatorname{Nat}.\operatorname{card}\left(\operatorname{Pencil}\left(I, p\right)\right) = k\right) \Rightarrow\\&\left(\forall b : B, k \le \operatorname{Nat}.\operatorname{card}\left(\operatorname{Block}\left(I, b\right)\right)\right) \Rightarrow\\&\left(0 < K\right) \Rightarrow\\&\operatorname{vertexConnectivity}\left(\operatorname{graph}\left(I, K\right)\right) = k\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

The relation I records incidence between points of P and blocks of B. A point's pencil is the subtype of blocks incident to it, and each block is represented by the subtype of points incident to that block.

Deleting the k flags of one point isolates its clone clique. For two distinct points, pair their pencils by matching their common block to itself. The common block gives the direct two-flag route. Each other pair of blocks gives a route through a clone at their intersection. An internal clone determines the block through its point and the starting point. An internal flag determines the matched pair by its block. Thus fewer than k deletions cannot hit every route.

Within each block, the options consisting of a flag and a designated clone at its point are pairwise disjoint. Each surviving flag can reach a surviving clone using an intact option. Thus the k pencil flags form a minimum vertex cut.

**Theorem 1.3 (The minimum of two edge cuts).**

$$\begin{aligned}&\forall (P : \operatorname{Type} u) (B : \operatorname{Type} v) (I : P \to \left(B \to \operatorname{Prop}\right)) (K k : \mathbb{N})\\&[\operatorname{Finite}\left(P\right)] [\operatorname{Finite}\left(B\right)] [\operatorname{Nontrivial}\left(P\right)],\\&\left(\operatorname{UniqueJoiningBlock}\left(I\right)\right) \Rightarrow\\&\left(\forall b, c : B, b \neq c \Rightarrow \exists r : P, \operatorname{I}\left(r, b\right) \land \operatorname{I}\left(r, c\right)\right) \Rightarrow\\&\left(\forall p : P, \operatorname{Nat}.\operatorname{card}\left(\operatorname{Pencil}\left(I, p\right)\right) = k\right) \Rightarrow\\&\left(\forall b : B, \operatorname{Nat}.\operatorname{card}\left(\operatorname{Block}\left(I, b\right)\right) = k\right) \Rightarrow\\&\left(2 \le k\right) \Rightarrow\\&\left(0 < K\right) \Rightarrow\\&\operatorname{IsGreatest}\left(\{n : \mathbb{N} \mid \operatorname{IsEdgeConnected}\left(\operatorname{graph}\left(I, K\right), n\right)\}, \operatorname{min}\left(k + K - 1, k \left(k - 1\right)\right)\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

At threshold n, IsEdgeConnected means that deleting fewer than n edges leaves every pair of vertices reachable. For c = min(k+K−1,k(k−1)), the graph stays connected after any deletion of at most c−1 edges, and a cut of size c disconnects it.

The cut at one clone has k+K−1 edges. The cut at one point clique together with its flags has one edge for every other point, via the unique joining block. The other points partition into k sets of k−1 according to their joining blocks.

If a point clique splits into parts of sizes a and K−a, its a(K−a) internal crossings contribute at least K−1. Each of its k flags contributes a further incidence crossing. With point cliques intact, a split block with an opposing flag gives at least k−1 block crossings and all K incidence edges of that flag.

When every block is whole, a disagreeing incidence contributes K edges. Opposite-side points force distinct disagreements along the matched routes. If all points share a side, any opposite block supplies k disagreements.

When split blocks agree with their points, give each cross-side point pair m = min(K,k−1) slots. If the joining block is split, its two flags form a crossing edge that determines the point pair and receives its m ≤ k−1 slots. If the joining block is whole, use the incidence edge from the flag on the opposite side from its point clique to the clone indexed by the slot. The edge determines that opposing flag and the clone slot, leaving at most k−1 choices for the partner point in the block. The point sides supply at least v−1 pairs. This gives at least k times min(K,k−1) crossings and suffices for the stated minimum.

**Theorem 1.4 (The three invariants of a symmetric design).**

$$\begin{aligned}&\forall (P : \operatorname{Type} u) (B : \operatorname{Type} v) (I : P \to \left(B \to \operatorname{Prop}\right)) (K k : \mathbb{N})\\&[\operatorname{Fintype}\left(P\right)] [\operatorname{Finite}\left(B\right)] [\operatorname{Nonempty}\left(P\right)] [\operatorname{DecidableEq}\left(\operatorname{Vertex}\left(I, K\right)\right)],\\&\left(\operatorname{Nat}.\operatorname{card}\left(P\right) = \operatorname{Nat}.\operatorname{card}\left(B\right)\right) \Rightarrow\\&\left(3 \le k\right) \Rightarrow\\&\left(\operatorname{UniqueJoiningBlock}\left(I\right)\right) \Rightarrow\\&\left(\forall b : B, \operatorname{Nat}.\operatorname{card}\left(\{p : P \mid \operatorname{I}\left(p, b\right)\}\right) = k\right) \Rightarrow\\&\left(0 < K\right) \Rightarrow\\&\operatorname{vertexConnectivity}\left(\operatorname{graph}\left(I, K\right)\right) = k \land \left(\operatorname{IsGreatest}\left(\{n : \mathbb{N} \mid \operatorname{IsEdgeConnected}\left(\operatorname{graph}\left(I, K\right), n\right)\}, \operatorname{min}\left(k + K - 1, k \left(k - 1\right)\right)\right) \land \operatorname{girth}\left(\operatorname{graph}\left(I, K\right)\right) = 3\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity` (`✓ std3`). ∎

*Resolves.* `Problems/frasser-2026-expanded-flag-graph-connectivity` (proved) by `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-connectivity","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Problem 4 in §6.5 asks for vertex connectivity, edge connectivity, girth, and other structural properties. These formulas give the three named invariants for Definition 3.1, with the graph constructed directly from its finite symmetric design. Here edge connectivity is the greatest natural threshold n for which IsEdgeConnected holds for the graph.

The blocks through a point partition the other points into sets of size k−1. Hence every pencil has the same size. Counting flags by points and by blocks and using symmetry gives k blocks through each point. For a point outside a block, joining it to the k points of that block gives k distinct blocks through it, exhausting the pencil. Applying this to a point on a second block gives the needed intersection. Three distinct points of any block give the triangle.

For K equal to one the edge connectivity is k. The two edge-cut sizes first coincide at K equal to (k−1)², and the edge connectivity stays at k(k−1) from that value onward.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Connectivity](../../Combinatorics/Graph/MutualVisibility/Connectivity.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms](FrasserFlagAutomorphisms.md)
