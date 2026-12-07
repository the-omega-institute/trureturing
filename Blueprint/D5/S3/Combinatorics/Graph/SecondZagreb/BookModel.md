# The degree-product matrix and balanced book

## Abstract

The degree-product matrix and balanced book.

**Definition 1.1 (Second Zagreb matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.zagreb`

*Formalization.* `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.zagreb` (`✓ std3`).

*Citation.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

For a finite simple graph, the matrix has entry d(u)d(v) on adjacent vertex pairs and zero elsewhere.

**Definition 1.2 (Second Zagreb spectral radius).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.zagrebRadius`

*Formalization.* `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.zagrebRadius` (`✓ std3`).

*Citation.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

The radius uses the complex spectrum of the real degree-product matrix and takes its real value.

**Definition 1.3 (Cyclomatic number on connected graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.graphExcess`

*Formalization.* `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.graphExcess` (`✓ std3`).

*Citation.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

The integer edge count minus the vertex count plus one is the cyclomatic number for a connected graph.

**Definition 1.4 (The balanced book).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.balancedHubGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.balancedHubGraph` (`✓ std3`).

*Citation.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

For n ≥ q + 2, join the two spine vertices to each of q independent common neighbours. Add the spine edge and give the two vertices the ceiling and floor halves of the remaining n − q − 2 leaves.

**Theorem 1.5 (Feasibility of the balanced book).**

Lean statement: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.balancedHubGraph_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.balancedHubGraph_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Juan Wang, Tony Newton, Genjie Wang (2026). *The Maximum Second Zagreb Spectral Radius of Trees, Unicyclic Graphs and Bicyclic Graphs*. DOI: [10.48550/arXiv.2611.05057](https://doi.org/10.48550/arXiv.2611.05057). URL: <https://arxiv.org/pdf/2611.05057v2#page=15>.

*Commentary.*

For all natural n and q with q + 2 ≤ n, the balanced book has exactly n vertices, is connected, and has cyclomatic number q.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.balancedHubGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.balancedHubGraph_feasible`
- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.graphExcess`
- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.zagreb`
- Truth anchor: `D5/S3/Combinatorics/Graph/SecondZagreb/BookModel.zagrebRadius`
