# An additional graph for Caro et al. Problem 37

## Abstract

The generalized Petersen graph GP(7,2) has maximum odd independent open neighborhoods.

**Definition 1.1 (The graph GP(7,2)).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/CaroProblem37.gpGraph`

*Formalization.* `D5/S3/Combinatorics/OddIndependence/CaroProblem37.gpGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro, Mirko Petruševski, Riste Škrekovski and Zsolt Tuza (2025). *The odd independence number of graphs, I: Foundations and classical classes*. DOI: [10.48550/arXiv.2509.20763](https://doi.org/10.48550/arXiv.2509.20763). URL: <https://arxiv.org/abs/2509.20763v2>.

*Commentary.*

Take two copies of the integers modulo seven. On the outer ring, indices differ by ±1 across an edge. On the inner ring they differ by ±2. Each spoke joins the two vertices with the same index.

**Theorem 1.2 (Every open neighborhood attains the odd independence number three).**

Lean statement: `D5/S3/Combinatorics/OddIndependence/CaroProblem37.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/OddIndependence/CaroProblem37.result` (`✓ std3`). ∎

*Resolves.* `Problems/caro-et-al-odd-independence-problem-37-existence` (proved) by `D5/S3/Combinatorics/OddIndependence/CaroProblem37.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"caro-et-al-odd-independence-problem-37-existence","declaration_gid":"D5/S3/Combinatorics/OddIndependence/CaroProblem37.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro, Mirko Petruševski, Riste Škrekovski and Zsolt Tuza (2025). *The odd independence number of graphs, I: Foundations and classical classes*. DOI: [10.48550/arXiv.2509.20763](https://doi.org/10.48550/arXiv.2509.20763). URL: <https://arxiv.org/abs/2509.20763v2>.

*Commentary.*

GP(7,2) has fourteen vertices, is connected and triangle-free, and is regular of degree three. Every open neighborhood is odd independent of cardinality three. Every odd independent vertex set has cardinality at most three. The order distinguishes GP(7,2) from the ten-vertex Petersen graph, and nonbipartiteness excludes every complete bipartite graph.

Triangle-freeness gives independence of open neighborhoods. Distinct vertices have at most one common neighbor, and the center itself has three neighbors in its neighborhood. These counts give odd independence.

Two selected neighbors of a vertex force all three, since independence puts the vertex outside the set. For each proposed extra vertex, either it is adjacent to the selected neighborhood, or the enlarged set already contains two neighbors of a vertex whose forced neighborhood meets it by an edge. The ring adjacency equations restrict a nonconflicting extra vertex to offset ±3, except for two inner-ring vertices where the offset is ±1. For each orientation, the explicit forcing vertex is obtained by a ring step or spoke.

If no vertex has two selected neighbors, the closed neighborhoods of the selected vertices are pairwise disjoint. Each has four vertices, so at most three fit. The five-edge closed walk through outer indices 0, 1, 2 and inner indices 2, 0 gives nonbipartiteness, and the outer ring with its spokes gives connectedness. This answers the existence question and gives an example satisfying conditions (i), (ii), and (iii). The general classifications in these three conditions remain open.

## References

- Truth anchor: `D5/S3/Combinatorics/OddIndependence/CaroProblem37.gpGraph`
- Truth anchor: `D5/S3/Combinatorics/OddIndependence/CaroProblem37.result`
- Dependency: [D5/S3/Combinatorics/OddIndependence/OddCubeSyndrome](OddCubeSyndrome.md)
