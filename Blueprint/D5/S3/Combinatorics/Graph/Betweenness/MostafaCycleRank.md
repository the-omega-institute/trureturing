# Minimum cycle rank for two degree classes

## Abstract

The attained minimum cycle rank for two degree values in Mostafa's Problem 4.

**Definition 1.1 (Simultaneous reversal).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.Reverses`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.Reverses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The score sums fractional shortest-path contributions over unordered pairs of distinct endpoints outside the scored vertex. The three source correlations have positive denominators and equal minus one. The degree image has cardinality two. Spearman rho uses ascending midranks.

**Theorem 1.2 (Attained minimum cycle rank).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.minimum_cycle_rank_all_orders`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.minimum_cycle_rank_all_orders` (`✓ std3`). ∎

*Resolves.* `Problems/mostafa-2026-minimum-cycle-rank` (proved) by `D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.minimum_cycle_rank_all_orders`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mostafa-2026-minimum-cycle-rank","declaration_gid":"D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.minimum_cycle_rank_all_orders","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Every finite simple connected graph with simultaneous reversal and exactly two degree values has cycle rank at least six. A leaf has score zero and cannot strictly exceed the scores of the higher-degree vertices. If the smaller degree were two, `D5/B/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex` supplies the deletion property used to obtain a chain between distinct higher-degree vertices and a bypass of its interior. Strict cross-class reversal makes each endpoint score lower than its adjacent interior score. Those two comparisons contradict `D5/B/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic`.

With minimum degree at least three, handshaking makes a cycle rank below six possible only at order at most eight. The minimum-order theorem gives order at least eight. At order eight, a rank below six forces twelve edges and degree three at every vertex, violating degree diversity two.

The native minimum-order graph has eight vertices and thirteen edges, so it attains cycle rank six. The theorem quantifies over all finite orders at degree diversity two. The minima at degree diversity three and above are outside its scope.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaCycleRank.minimum_cycle_rank_all_orders`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.Reverses`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex](MostafaCutVertex.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic](MostafaEdgeTraffic.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder](MostafaMinimumOrder.md)
