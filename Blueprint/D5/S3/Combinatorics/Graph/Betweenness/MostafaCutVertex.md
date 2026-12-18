# Maximum-degree vertex deletion under perfect Kendall reversal

## Abstract

Deleting a maximum-degree vertex preserves mutual reachability under perfect Kendall reversal.

**Theorem 1.1 (Reachability after deleting a maximum-degree vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex.preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex.preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

In a finite simple connected graph, tau-b equal to minus one forces the Kendall denominator to be positive. The denominator is a real square root, and division by zero gives zero in the formal definition. The equality forces strictly reversed scores for unequal degrees and equal scores for equal degrees. Every maximum-degree vertex thus minimizes native geodesic betweenness.

If deleting a vertex disconnects the graph, take a smallest remaining component and a vertex in that component farthest from the deleted vertex in the original graph distance. Every endpoint pair crossing from the component to its complement among the remaining vertices contributes one to the deleted vertex. A shortest walk through the farthest vertex with that vertex internal must have both endpoints in its component. Its betweenness is at most the number of unordered pairs among the other vertices of the component, strictly below the crossing-pair count. Hence deleting a minimizer preserves mutual reachability.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex.preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one`
