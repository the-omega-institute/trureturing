# Minimum order for two degree classes

## Abstract

The attained minimum order for two degree values in Mostafa's Problem 4.

**Definition 1.1 (Simultaneous reversal).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.Reverses`

*Formalization.* `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.Reverses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Degree diversity is the cardinality of the degree image. Goodman–Kruskal gamma and Kendall tau-b count unordered pairs of distinct vertices. The two factors under the Kendall square root count pairs untied in degree and pairs untied in betweenness, respectively. Spearman rho is the Pearson correlation of ascending midranks. Each denominator is positive.

**Theorem 1.2 (Strict reversal across degree classes).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.strict_cross_class`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.strict_cross_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

A positive Kendall denominator and tau-b equal to minus one force zero concordant pairs and zero pairs tied only in betweenness. Every pair of different degrees therefore has strictly reversed betweenness.

**Theorem 1.3 (First nonempty walk layer).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics.firstWalkLength_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics.firstWalkLength_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

A shortest walk is a path of length below the vertex count. Scanning the native walk layers in increasing length therefore finds the graph distance exactly when the endpoints are reachable.

**Theorem 1.4 (Exact native betweenness).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics.score_eq_betweenness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics.score_eq_betweenness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Each nonempty shortest layer gives the denominator and its restriction to walks through the vertex gives the numerator. The ordered representatives enumerate the unordered pairs outside the vertex once.

**Theorem 1.5 (Exclusion through order seven).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The refuted claim asserts strict cross-class reversal in a connected graph of order one through seven with two degree values. The Yoshida prefix catalogues cover these graphs after a permutation and a possible complement. Kernel reduction checks both orientations of every entry. A graph isomorphism preserves degree and bijects the shortest walks, preserving membership of the scored vertex.

**Theorem 1.6 (Attained minimum order).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order` (`✓ std3`). ∎

*Resolves.* `Problems/mostafa-2026-minimum-order` (proved) by `D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mostafa-2026-minimum-order","declaration_gid":"D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Every connected finite simple graph with simultaneous reversal and two degree values has at least eight vertices. Perfect Kendall reversal forces strict cross-class reversal, which the finite refutation excludes through order seven.

For attainment, match a triangle to an independent triple and join all three independent vertices to both vertices of an adjacent pair. The proof checks reachability from vertex zero and checks the shortest-walk scores. The search and score soundness theorems establish connectivity and native betweenness. The six degree-three vertices have betweenness two, and the two degree-four vertices have betweenness three halves. The twelve cross-class pairs are discordant, and the other sixteen pairs tie in both scores. All three denominators are positive, and gamma, tau-b and rho each equal minus one.

This settles the order component at degree diversity two. The minimum cyclomatic number and the minima at larger degree diversity remain separate questions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics.firstWalkLength_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BoundedGeodesics.score_eq_betweenness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder.minimum_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.Reverses`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaPerfectReversal.strict_cross_class`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSmallGraphs.result`
