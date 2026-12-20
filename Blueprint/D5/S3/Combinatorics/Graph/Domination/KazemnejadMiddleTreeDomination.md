# Total outer-connected domination of middle graphs of trees

## Abstract

A finite tree of order at least two has total outer-connected domination number of its middle graph equal to its order exactly when it is a one-leaf corona of a tree.

**Definition 1.1 (Middle graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.middle`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.middle` (`✓ std3`).

*Citation.* Farshad Kazemnejad, Behnaz Pahlavsay, Elisa Palezzato, and Michele Torielli (2023). *Total outer-connected domination number of middle graphs*. DOI: [10.48550/arXiv.2308.02127](https://doi.org/10.48550/arXiv.2308.02127). URL: <https://arxiv.org/abs/2308.02127v1>.

*Commentary.*

The vertices are original vertices and original edges. Adjacency is incidence or adjacency of edges in the line graph.

**Definition 1.2 (Total outer-connected domination).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.TotalOuterConnected`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.TotalOuterConnected` (`✓ std3`).

*Citation.* Farshad Kazemnejad, Behnaz Pahlavsay, Elisa Palezzato, and Michele Torielli (2023). *Total outer-connected domination number of middle graphs*. DOI: [10.48550/arXiv.2308.02127](https://doi.org/10.48550/arXiv.2308.02127). URL: <https://arxiv.org/abs/2308.02127v1>.

*Commentary.*

Every vertex has a neighbor in the selected set, and the induced graph on its complement is connected.

**Definition 1.3 (Minimum size).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.gammaTC`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.gammaTC` (`✓ std3`).

*Citation.* Farshad Kazemnejad, Behnaz Pahlavsay, Elisa Palezzato, and Michele Torielli (2023). *Total outer-connected domination number of middle graphs*. DOI: [10.48550/arXiv.2308.02127](https://doi.org/10.48550/arXiv.2308.02127). URL: <https://arxiv.org/abs/2308.02127v1>.

*Commentary.*

For finite nontrivial trees the feasible sizes form a nonempty set of natural numbers, and the infimum is its minimum.

**Definition 1.4 (One-leaf corona).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.leafCorona`

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.leafCorona` (`✓ std3`).

*Citation.* Farshad Kazemnejad, Behnaz Pahlavsay, Elisa Palezzato, and Michele Torielli (2023). *Total outer-connected domination number of middle graphs*. DOI: [10.48550/arXiv.2308.02127](https://doi.org/10.48550/arXiv.2308.02127). URL: <https://arxiv.org/abs/2308.02127v1>.

*Commentary.*

Attach a distinct fresh leaf to each vertex of the base graph.

**Theorem 1.5 (Classification in Problem 3.13).**

Lean statement: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.result` (`✓ std3`). ∎

*Resolves.* `Problems/kazemnejad-pahlavsay-palezzato-torielli-2023-problem-3-13` (proved) by `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kazemnejad-pahlavsay-palezzato-torielli-2023-problem-3-13","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Farshad Kazemnejad, Behnaz Pahlavsay, Elisa Palezzato, and Michele Torielli (2023). *Total outer-connected domination number of middle graphs*. DOI: [10.48550/arXiv.2308.02127](https://doi.org/10.48550/arXiv.2308.02127). URL: <https://arxiv.org/abs/2308.02127v1>.

*Commentary.*

A connected complement in the middle graph determines a connected set of original vertices by retaining original vertices and the endpoints of retained edges. Acyclicity forces all internal edges of that set to occur in the complement. Each touched vertex must then have a neighbor outside the touched set by total domination.

The minimum is twice the difference between the tree order and the largest size of a connected vertex set whose vertices all have an outside neighbor. Retaining all vertices and internal edges of a maximizing set attains that bound.

Outside neighbors chosen at distinct vertices are distinct by acyclicity. At equality the chosen edges and the internal edges give a spanning tree. The base of a one-leaf corona gives the reverse implication.

The two-vertex tree has minimum two and comes from a singleton base. The one-vertex input has no total dominating set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.TotalOuterConnected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.gammaTC`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.leafCorona`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.middle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/KazemnejadMiddleTreeDomination.result`
- Dependency: [D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination](HypercubeWellTotalDomination.md)
