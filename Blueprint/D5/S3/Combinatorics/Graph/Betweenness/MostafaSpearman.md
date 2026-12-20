# Mostafa Open Problem 1

## Abstract

Strict positivity of Spearman's degree–betweenness correlation.

**Theorem 1.1 (Spearman positivity for trees and nonregular unicyclic graphs).**

$$\left(\mathrm{Connected}\left(G\right) \land \left(\left(\mathrm{IsTree}\left(G\right) \land 3 \le n\right) \lor \left(4 \le n \land \left(m = n \land \left(\exists u \in V,\; \exists v \in V,\; \mathrm{d}\left(u\right) \ne \mathrm{d}\left(v\right)\right)\right)\right)\right)\right) \Rightarrow \left(0 < \mathrm{rankDot}\left(d, d\right) \land \left(0 < \mathrm{rankDot}\left(b, b\right) \land 0 < \mathrm{Spearman}\left(d, b\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos` (`✓ std3`). ∎

*Resolves.* `Problems/mostafa-2026-spearman-positivity` (proved) by `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mostafa-2026-spearman-positivity","declaration_gid":"D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The quantification is over every finite vertex type and every connected simple graph on it. The scores d and b are native degree and unnormalized geodesic betweenness. Both centered midrank sums of squares are positive, so the Pearson denominator is positive. Combined with Mostafa's Theorem 1.1, this gives a common positive sign with Kendall's tau-b.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/MostafaFiniteRank](MostafaFiniteRank.md)
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph](MostafaSpearmanGraph.md)
