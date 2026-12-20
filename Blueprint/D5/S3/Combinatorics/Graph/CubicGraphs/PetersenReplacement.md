# Exact three-matching coverage of one-part Petersen replacements

## Abstract

Exact three-matching coverage of one-part Petersen replacements

Agarský's thesis, §4.1, uses the circular ladder and vertex-deleted Petersen block. Restricting replacements to a single part permits the odd-block count. The denominator and the attaining triple are on the same native graph.

**Theorem 1.1 (Order of a one-part replacement).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.card_vertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.card_vertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

For arbitrary finite parts X and Y, the order is card Y + card X + 8a, where a is the number of selected fibers. Selected fibers have nine vertices and the other fibers have one.

**Theorem 1.2 (Maximum coverage of the replacement).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.exact_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.exact_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The three-matching union has at most 3t + 9a edges for every triple, and a triple of perfect matchings attains this count. The graph has 3t + 12a edges. Thus the maximum ratio is (t + 3a)/(t + 4a) for every finite part size, selection, and assignment of the three ports. Total rational division gives zero when the graph is empty. Charge edges to their unique replaceable fiber, use the odd-block crossing result, restore the Petersen root, and lift the three base matching classes simultaneously.

**Theorem 1.3 (Cubic replacement).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

The disjoint, bijective matching classes on the base and the three distinct Petersen ports give every vertex degree three, for all selections and port assignments.

**Theorem 1.4 (Port labels of selected fibers).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.endpoint_val_of_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.endpoint_val_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

When a fiber is selected, its indexed endpoint has the assigned Petersen port label.

**Theorem 1.5 (External adjacency in a replacement).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.adj_external`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.adj_external` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

An edge joins an outside vertex and a fiber vertex exactly when they are the endpoints of one indexed base edge.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.adj_external`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.card_vertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.cubic`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.endpoint_val_of_mem`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.exact_ratio`
- Dependency: [D5/S3/Combinatorics/Graph/CubicGraphs/OddBlockMatchings](OddBlockMatchings.md)
