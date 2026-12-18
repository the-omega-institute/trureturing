# Domatic bounds for split graphs excluding a balanced double star

## Abstract

An explicit minimum-degree domatic bound for split graphs excluding an induced balanced double star.

**Definition 1.1 (Domatic coloring).**

$$\operatorname{IsDomatic}\left(G, color\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.IsDomatic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Quentin Chuet, Selma Djelloul, Hoang La, François Pirot, Hossein Zaredehabadi (2026). *A Domatic Analogue of χ-Bounded Graph Classes and the Gyárfás–Sumner Conjecture*. DOI: [10.48550/arXiv.2606.02030](https://doi.org/10.48550/arXiv.2606.02030). URL: <https://arxiv.org/abs/2606.02030v1>.

*Commentary.*

A coloring is domatic when every color occurs at a vertex of every closed neighborhood. The closed neighborhood contains the vertex itself and all its neighbors.

**Definition 1.2 (Binding function).**

$$\operatorname{binding}\left(r, \delta\right) = \operatorname{min}\left(\delta+1, \left\lfloor\frac{\delta+1}{r}\right\rfloor+1\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.binding` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Quentin Chuet, Selma Djelloul, Hoang La, François Pirot, Hossein Zaredehabadi (2026). *A Domatic Analogue of χ-Bounded Graph Classes and the Gyárfás–Sumner Conjecture*. DOI: [10.48550/arXiv.2606.02030](https://doi.org/10.48550/arXiv.2606.02030). URL: <https://arxiv.org/abs/2606.02030v1>.

*Commentary.*

The parameter r is the positive number of leaves at each center. The input delta is the minimum degree. Division is natural-number division.

**Theorem 1.3 (Split graphs excluding the induced double star are DOM-bounded).**

$$k-1 \le \delta \land r(k-1) \le \delta+1 \Rightarrow \operatorname{HasDomaticColoring}\left(G, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.result` (`✓ std3`). ∎

*Resolves.* `Problems/chuet-split-graphs-balanced-double-star-domatic` (proved) by `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chuet-split-graphs-balanced-double-star-domatic","declaration_gid":"D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Quentin Chuet, Selma Djelloul, Hoang La, François Pirot, Hossein Zaredehabadi (2026). *A Domatic Analogue of χ-Bounded Graph Classes and the Gyárfás–Sumner Conjecture*. DOI: [10.48550/arXiv.2606.02030](https://doi.org/10.48550/arXiv.2606.02030). URL: <https://arxiv.org/abs/2606.02030v1>.

*Commentary.*

Fix r at least one and a nonempty finite simple graph whose vertices are the disjoint union of a clique C and an independent set I. Exclude every induced double star with adjacent centers and exactly r leaves on each center. Under the displayed inequalities, every positive palette size k admits a domatic coloring.

For k greater than one and nonempty I, a clique vertex is eligible if it has a neighbor in I. Give distinct colors to the top k minus one eligible clique vertices by their number of neighbors in I. For a missing vertex–color pair in I, use its unchosen clique neighbors as candidates. Two opposing neighborhood differences of size at least r would give the induced double star. The ordering thus bounds each candidate's incidence with missing colors. Each list has at least as many entries as the maximum incidence, with a positive common bound. Double counting and Hall give a different representative for every pair.

Give each matched representative the missing color of its pair, then give every unassigned vertex the final color. A clique vertex sees that color at an independent neighbor, or at itself if it has no such neighbor. A one-color palette is immediate, and when I is empty the clique can use every color directly.

For every r at least one, binding is positive everywhere and eventually at least any prescribed natural number. Every graph in the class admits a domatic coloring with exactly binding(r, delta) colors. This answers Problem 3 in Section 8.3.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.IsDomatic`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.binding`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic.result`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette](AffinePalette.md)
