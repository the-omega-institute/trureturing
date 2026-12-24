# Odd-block matching transfer and Petersen matching bounds

## Abstract

Odd-block matching transfer and Petersen matching bounds

The crossing count follows the quasi-bipartite argument of Karabáš, Máčajová, Nedela and Škoviera, Theorems 6.8 and 6.10. Petersen matching facts appear in Esperet and Mazzuoccolo, Lemma 6. Finite calculations are used inside the arbitrary-graph proof chain.

**Theorem 1.1 (Odd blocks have exactly one matching crossing).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.existsUnique_crossing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.existsUnique_crossing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

If there are at most as many outside vertices as odd blocks and no edges between different blocks, every perfect matching selects exactly one crossing endpoint pair per block. Parity gives a pair per block. Their distinct outside endpoints exhaust the outside set.

**Theorem 1.2 (Restriction exposes the joining vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.restrict_nearPerfect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.restrict_nearPerfect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

A perfect matching with a unique crossing in a block restricts to a matching of that block with precisely the crossing endpoint exposed.

**Theorem 1.3 (Lifting compatible block matchings).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.lift_isPerfectMatching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.lift_isPerfectMatching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

For a bijection from blocks to outside vertices and compatible joining edges, the lift is a native perfect matching exactly when each block matching exposes its designated endpoint.

**Theorem 1.4 (Opening a Petersen matching).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.open_nearPerfect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.open_nearPerfect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Deleting a root from a perfect matching leaves a matching exposing its former mate in the induced vertex-deleted graph.

**Theorem 1.5 (Closing a block matching).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_isPerfectMatching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_isPerfectMatching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Reattach the deleted root by an allowed edge. The resulting matching is perfect exactly when the interior matching exposes the chosen endpoint.

**Theorem 1.6 (Petersen triple union cardinality).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.triple_union_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.triple_union_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Three perfect matchings of the ten-vertex Petersen graph cover five, nine, or twelve edges according to whether their edge sets give one, two, or three distinct sets. The first-uncovered-vertex enumeration is complete for native perfect matchings.

**Theorem 1.7 (Petersen attainment with distinct matchings).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.triple_union_eq_of_distinct_matchings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.triple_union_eq_of_distinct_matchings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Three perfect matchings with pairwise distinct edge sets cover twelve edges. Three distinct prescribed edges at a common vertex ensure the matching edge sets are pairwise distinct.

**Theorem 1.8 (Prescribed Petersen matching edge).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.exists_perfect_matching_at_port`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.exists_perfect_matching_at_port` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Every prescribed Petersen edge belongs to some perfect matching.

**Theorem 1.9 (Petersen cubicity).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The Petersen graph has three neighbors at each vertex.

**Theorem 1.10 (Petersen edge count).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.card_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.card_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The Petersen graph has fifteen edges.

**Theorem 1.11 (No interblock edges in the constructed graph).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.noInterblockEdges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.noInterblockEdges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The dependent sum graph places internal edges only within the same fiber.

**Theorem 1.12 (Outside vertices are independent).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.outside_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.outside_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

No two vertices in the outside part are adjacent.

**Theorem 1.13 (Internal adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.graph_adj_internal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.graph_adj_internal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Adjacency between vertices of a fiber agrees with its specified internal graph.

**Theorem 1.14 (External adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.graph_adj_external`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.graph_adj_external` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Adjacency between a fiber vertex and an outside vertex is exactly the specified port relation.

**Theorem 1.15 (Joining edges of the lifted matching).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.lift_adj_external`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.lift_adj_external` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

A lifted matching joins precisely the selected port vertex to its assigned outside mate.

**Theorem 1.16 (Adjacency at a restored root).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_adj_root`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_adj_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The closed matching joins the restored root to precisely the exposed endpoint.

**Theorem 1.17 (Interior adjacency after closing).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_adj_interior`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_adj_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The closed matching preserves adjacency between the remaining vertices.

**Theorem 1.18 (Edge membership).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.mem_matchingEdges`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.mem_matchingEdges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

Membership in the finite matching edge set is membership in the native subgraph edge set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.card_edges`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_adj_interior`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_adj_root`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.close_isPerfectMatching`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.cubic`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.existsUnique_crossing`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.exists_perfect_matching_at_port`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.graph_adj_external`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.graph_adj_internal`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.lift_adj_external`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.lift_isPerfectMatching`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.mem_matchingEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.noInterblockEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.open_nearPerfect`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.outside_independent`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.restrict_nearPerfect`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.triple_union_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings.triple_union_eq_of_distinct_matchings`
