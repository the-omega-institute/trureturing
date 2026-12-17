# Graphical Stirling counts and separated marks

## Abstract

The marked and ordinary graphical Stirling counts agree throughout the declared range exactly when no sufficiently short supported cycle contains two marks.

**Definition 1.1 (Supported permutations).**

Lean statement: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.Supported`

*Formalization.* `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.Supported` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi, Madjid Mirzavaziri (2026). *On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families*. DOI: [10.48550/arXiv.2602.02046](https://doi.org/10.48550/arXiv.2602.02046). URL: <https://arxiv.org/abs/2602.02046v1>.

*Commentary.*

For a simple graph G on Fin n and a permutation p of Fin n, support means that every vertex moved by p is adjacent to its successor under p. This includes the closing edge of every nontrivial cycle. A fixed point needs no edge.

**Definition 1.2 (The ordinary first-kind count).**

Lean statement: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.graphicalStirling`

*Formalization.* `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.graphicalStirling` (`✓ std3`).

*Citation.* Daniel Yaqubi, Madjid Mirzavaziri (2026). *On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families*. DOI: [10.48550/arXiv.2602.02046](https://doi.org/10.48550/arXiv.2602.02046). URL: <https://arxiv.org/abs/2602.02046v1>.

*Commentary.*

For a simple graph G on Fin n and a natural number k, count supported permutations with exactly k orbits, including the fixed points. The orbits with their cyclic successor maps give a partition into supported cyclic orders. Conversely, gluing the chosen successor maps on the disjoint blocks gives the permutation. These maps are inverse and preserve the number of blocks.

Every supported cyclic order contributes separately. Cyclic rotations describe the same order, and reversal gives a second order for a cycle of length at least three. A singleton contributes one choice, and an adjacent pair has one order using the edge in both directions. The factorial (m − 1)! counts all cyclic orders on m vertices before the graph condition is imposed. A four-vertex cycle graph supports two of the six orders on its full vertex set. Read Definition 4.1 with Section 2 and Theorems 3.7, 3.9, and 4.3 of draft v1.

In Example 2.3, Table 1 on page 3 gives 4 for the k = 3 row of type (C₃, C₁, C₁) for the wheel W₄. Under the oriented convention each of its four triangles through the hub has two orientations, giving 8 in that row.

**Definition 1.3 (The marked first-kind count).**

Lean statement: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.graphicalRStirling`

*Formalization.* `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.graphicalRStirling` (`✓ std3`).

*Citation.* Daniel Yaqubi, Madjid Mirzavaziri (2026). *On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families*. DOI: [10.48550/arXiv.2602.02046](https://doi.org/10.48550/arXiv.2602.02046). URL: <https://arxiv.org/abs/2602.02046v1>.

*Commentary.*

For a simple graph G on Fin n, a marked set R of vertices and a natural number k, count those same supported permutations with exactly k orbits whose distinct marks lie in distinct orbits. Under the bijection this keeps the same cyclic-order multiplicities and requires the marked vertices to occupy distinct blocks. The paper's first r labels are the vertices of Fin n with values below r.

**Theorem 1.4 (The obstruction in Problem 6.4).**

Lean statement: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4` (`✓ std3`). ∎

*Resolves.* `Problems/yaqubi-mirzavaziri-2026-graphical-stirling-problem-6-4` (proved) by `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yaqubi-mirzavaziri-2026-graphical-stirling-problem-6-4","declaration_gid":"D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Daniel Yaqubi, Madjid Mirzavaziri (2026). *On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families*. DOI: [10.48550/arXiv.2602.02046](https://doi.org/10.48550/arXiv.2602.02046). URL: <https://arxiv.org/abs/2602.02046v1>.

*Commentary.*

Let n be a natural number and G a simple graph on Fin n. Fix a marked set R of size r with r at least one. The marked and ordinary counts are equal for every natural k with r ≤ k ≤ n if and only if no supported nontrivial cycle of length at most n − r + 1 contains two distinct vertices of R.

Equality at a given k means that every supported permutation with k cycles passes the mark-separation filter. If one of its cycles contains two marks and has length m, the other k − 1 cycles take at least one vertex each, so m + k − 1 ≤ n and m ≤ n − r + 1. Conversely, a supported cycle of length m through two marks gives a supported permutation by fixing all other vertices. It has n − m + 1 cycles, a value in the declared range, and fails the filter.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.Supported`
- Truth anchor: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.graphicalRStirling`
- Truth anchor: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.graphicalStirling`
- Truth anchor: `D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1.problem_6_4`
