# Strict bounds for bicyclic graphs with leaves

## Abstract

The degree profile and scores of a graph with a leaf imply a strict pair-count inequality at order seventeen or greater.

**Theorem 1.1 (Bounds from degree and score classes).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph.bicyclic_count_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph.bicyclic_count_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Leaves have zero internal geodesic traffic. The bicyclic degree identity controls the numbers of degree-two and higher-degree vertices. These classes give a lower bound on concordant pairs and an upper bound on discordant pairs.

**Theorem 1.2 (Strict inequality at large orders).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph.strict_bicyclic_with_leaf`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph.strict_bicyclic_with_leaf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

For a connected finite simple graph with n vertices, n plus one edges, n at least seventeen and at least one leaf, four times the discordant count is strictly less than n minus six times the concordant count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph.bicyclic_count_bounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph.strict_bicyclic_with_leaf`
