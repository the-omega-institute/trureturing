# Degree classes and geodesic betweenness

## Abstract

The unordered geodesic score and the degree and zero-score conditions for the rank estimate.

**Definition 1.1 (Unordered geodesic betweenness).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.betweenness`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.betweenness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Sum one shortest-path fraction per unordered off-diagonal pair outside the scored vertex. The unordered fraction is well defined by `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction_swap`.

**Theorem 1.2 (The graph hypotheses for finite ranks).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.source_graph_hypotheses`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.source_graph_hypotheses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Both source graph classes have positive degree, a leaf, at most as many hubs as leaves, and at least one vertex of positive betweenness. In the unicyclic case a hub on the unique cycle supplies the positive score. The source statement uses the native edge-set cardinality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.betweenness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.source_graph_hypotheses`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction_swap`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses](UnicyclicScoreClasses.md)
