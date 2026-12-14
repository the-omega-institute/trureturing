# Connectivity and girth of expanded flag graphs

## Abstract

The expanded flag graph of a finite symmetric 2-(v,k,1) design has vertex connectivity k, edge connectivity min(k+K−1,k(k−1)), and girth three.

**Theorem 1.1 (Girth from a block triangle).**

$$\operatorname{girth}\left(\operatorname{graph}\left(I, K\right)\right) = 3$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Three distinct points in a block supply three distinct flags with the same block coordinate. They form a cycle of length three. Every cycle in a simple graph has length at least three. This result needs one such block and allows every clone count K.

**Theorem 1.2 (The point pencil gives a minimum vertex cut).**

$$\operatorname{vertexConnectivity}\left(\operatorname{graph}\left(I, K\right)\right) = k$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Assume finite point and block types, at least two points, positive K, k blocks through each point, and at least k points per block. Distinct points have a unique joining block. Distinct blocks meet.

Deleting the k flags of one point isolates its clone clique. For two distinct points, pair their pencils by matching their common block to itself. The common block gives the direct two-flag route. Each other pair of blocks gives a route through a clone at their intersection. An internal clone determines the block through its point and the starting point. An internal flag determines the matched pair by its block. Thus fewer than k deletions cannot hit every route.

Within each block, the options consisting of a flag and a designated clone at its point are pairwise disjoint. Each surviving flag can reach a surviving clone using an intact option.

**Theorem 1.3 (The minimum of two edge cuts).**

$$lambda = \operatorname{min}\left(k + K - 1, k \left(k - 1\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Use the vertex-connectivity hypotheses with exactly k points per block and k at least two. The theorem states that the displayed value is the greatest natural number n for which deleting fewer than n edges always preserves connectivity.

The cut at one clone has k+K−1 edges. The cut at one point clique together with its flags has one edge for every other point, via the unique joining block. The other points partition into k sets of k−1 according to their joining blocks.

If a point clique splits into parts of sizes a and K−a, its a(K−a) internal crossings contribute at least K−1. Each of its k flags contributes a further incidence crossing. With point cliques intact, a split block with an opposing flag gives at least k−1 block crossings and all K incidence edges of that flag.

When every block is whole, a disagreeing incidence contributes K edges. Opposite-side points force distinct disagreements along the matched routes. If all points share a side, any opposite block supplies k disagreements.

When split blocks agree with their points, assign min(K,k−1) copies to each cross-side point pair. Its unique block supplies a flag edge if split, or an incidence edge at the opposing flag if whole. Each crossing edge receives at most k−1 copies, since a flagged point in a block has k−1 possible partners. The point sides supply at least v−1 pairs. This gives at least k times min(K,k−1) crossings and suffices for the stated minimum.

**Theorem 1.4 (The three invariants of a symmetric design).**

$$\operatorname{vertexConnectivity}\left(\operatorname{graph}\left(I, K\right)\right) = k \land \left(lambda = \operatorname{min}\left(k + K - 1, k \left(k - 1\right)\right) \land \operatorname{girth}\left(\operatorname{graph}\left(I, K\right)\right) = 3\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity` (`✓ std3`). ∎

*Resolves.* `Problems/frasser-2026-expanded-flag-graph-connectivity` (proved) by `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity` and `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq` and `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block` and `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-connectivity","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-connectivity","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-connectivity","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frasser-2026-expanded-flag-graph-connectivity","declaration_gid":"D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Carlos E. Frasser (2026). *From Projective Planes to Symmetric Designs: Regular K-Geodetic Graphs via Clique-Expansion of Flag Graphs*. DOI: [10.48550/arXiv.2612.17499](https://doi.org/10.48550/arXiv.2612.17499). URL: <https://arxiv.org/abs/2612.17499v1>.

*Commentary.*

Problem 4 in §6.5 asks for vertex connectivity, edge connectivity, girth, and other structural properties. These formulas give the three named invariants for Definition 3.1, with the graph constructed directly from its finite symmetric design. The hypotheses express nonempty points, equally many points and blocks, k points per block, a unique joining block for each distinct pair, k at least three, and K positive.

The blocks through a point partition the other points into sets of size k−1. Hence every pencil has the same size. Counting flags by points and by blocks and using symmetry gives k blocks through each point. For a point outside a block, joining it to the k points of that block gives k distinct blocks through it, exhausting the pencil. Applying this to a point on a second block gives the needed intersection. Three distinct points of any block give the triangle.

For K equal to one the edge connectivity is k. The two edge-cut sizes first coincide at K equal to (k−1)², and the edge connectivity stays at k(k−1) from that value onward.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.edgeConnectivity_eq`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.girth_eq_three_of_block`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.symmetricDesign_connectivity`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.vertexConnectivity_eq`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Connectivity](../../Combinatorics/Graph/MutualVisibility/Connectivity.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/FrasserFlagAutomorphisms](FrasserFlagAutomorphisms.md)
