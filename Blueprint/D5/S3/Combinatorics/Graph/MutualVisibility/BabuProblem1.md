# Distance-two visibility coloring of block graphs

## Abstract

A minimum over cut-vertex open neighborhoods characterizes when the distance-two mutual-visibility coloring number of a finite block graph equals its clique partition number.

**Theorem 1.1 (Cut-neighborhood minimum and equality criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.result` (`✓ std3`). ∎

*Resolves.* `Problems/babu-bresar-lakshmanan-samadi-2025-problem-1` (proved) by `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"babu-bresar-lakshmanan-samadi-2025-problem-1","declaration_gid":"D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

A block is a maximal connected subgraph whose deletion of any vertex leaves a preconnected graph. The hypothesis makes each block complete. It includes disconnected block graphs and the empty graph.

A distance-two mutual-visibility class uses original-host geodesics of length at most two, with every internal vertex outside the class. For distinct endpoints the witnesses are an edge or a common neighbor outside the class. In a block graph each class is a clique or lies in the open neighborhood of a cut vertex.

Every simple cycle has clique support, which yields chordality. Greedy simplicial elimination gives a clique cover and independent set of equal size on every induced remainder. Hereditary admissibility equates finite overlapping cover minima and partition minima.

Write A for the cut vertices, N(S) for the union of open neighborhoods of S, and alpha for independence number. The minimum coloring number is the minimum of |S| + alpha(G minus N(S)) over S contained in A. The empty choice is feasible. Equality with the clique partition number holds precisely when every such choice decreases independence number by at most |S|.

The formal result quantifies over finite vertex types, including the empty type. The incidence-tree linear-time decision method is a mathematical algorithm with finite computational corroboration.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem1.result`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/EliminationForest](../Chordal/EliminationForest.md)
- Dependency: [D5/S3/Combinatorics/Graph/Eccentric/SubgraphCoreBlock](../Eccentric/SubgraphCoreBlock.md)
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring](DistanceTwoColoring.md)
