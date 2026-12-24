# The upper conductance interval in Question 1.7

## Abstract

The conductance of a finite simple graph with at least two vertices and without isolated vertices avoids the open interval from 5/7 to 3/4.

**Theorem 1.1 (Exclusion of the open interval).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(G.\operatorname{Adj}\right)] (\forall v \in V,\; 0 < G.\operatorname{degree}\left(v\right)) \Rightarrow ((2 \le \operatorname{Fintype}.\operatorname{card}\left(V\right)) \Rightarrow (\neg (\exists S \in \operatorname{Finset}\left(V\right),\; \operatorname{NontrivialSplit}\left(S\right) \land \left((\forall T \in \operatorname{Finset}\left(V\right),\; (\operatorname{NontrivialSplit}\left(T\right)) \Rightarrow (\operatorname{rationalConductance}\left(G, S\right) \le \operatorname{rationalConductance}\left(G, T\right))) \land \left(\frac{5}{7} < \operatorname{rationalConductance}\left(G, S\right) \land \operatorname{rationalConductance}\left(G, S\right) < \frac{3}{4}\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap` (`✓ std3`). ∎

*Resolves.* `Problems/bassan2026-conductance-upper-interval` (proved) by `D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bassan2026-conductance-upper-interval","declaration_gid":"D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Michal Bassan; Dániel G. Simon; Fiona Skerman; Sam Spiro (2026). *What are the Possible Values of the Conductance of a Graph?*. DOI: [10.48550/arXiv.2612.13221](https://doi.org/10.48550/arXiv.2612.13221). URL: <https://arxiv.org/abs/2612.13221v1>.

*Commentary.*

Michal Bassan, Dániel G. Simon, Fiona Skerman, and Sam Spiro ask about two intervals in §1, Question 1.7, p. 4 of arXiv:2612.13221v1. This theorem treats the upper interval (5/7, 3/4). The lower interval (2/3, 5/7) is outside its scope. The finite simple graph has at least two vertices, and each degree is positive. A nontrivial split has two nonempty sides, and its rational conductance divides the number of edges crossing the split by the smaller degree sum. The cut S is required to attain the minimum over all such splits, which exist by the cardinality condition. Disconnected graphs are included and have conductance zero. A good cut bounds the minimum by 5/7. In the remaining cases the graph is a star, a triangle, or a complete graph on five vertices, with respective minima 1, 1, and 3/4.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Conductance/UpperInterval.no_attained_rational_min_in_open_gap`
