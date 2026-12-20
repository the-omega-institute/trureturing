# The indexed even prism and its cut bounds

## Abstract

The indexed even prism and its cut bounds

The rung and two alternating rail equivalences index the three distinct base neighbors. This is the circular ladder used by Agarský. The physical realization uses the graph product of a cycle and the two-vertex complete graph.

**Theorem 1.1 (Every nontrivial prism cut has size at least three).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.three_le_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.three_le_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

If one partition side contains a vertex and excludes another, at least three edges of the base cross. A split rail has two transitions, and a crossing rung or a crossing edge on the opposite rail supplies the third. If neither rail splits, all rungs cross. The indexed graph is isomorphic to the physical circular ladder.

**Theorem 1.2 (The prism minus one vertex is connected).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.connected_delete_vertex`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.connected_delete_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The opposite rail stays intact, and every survivor reaches it directly or by a rung.

**Theorem 1.3 (Base edges and replacement joins).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.base_adj_iff_unique_external`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.base_adj_iff_unique_external` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

For a base adjacency between opposite parts, a unique vertex in the relevant fiber is adjacent to the untouched endpoint, and conversely. This holds for every choice of selected vertices and every assignment of ports.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.base_adj_iff_unique_external`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.connected_delete_vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism.three_le_cut`
- Dependency: [D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement](PetersenReplacement.md)
