# The lower conductance interval in Question 1.7

## Abstract

The conductance of a finite simple graph with at least two vertices and without isolated vertices avoids the open interval from 2/3 to 5/7.

**Theorem 1.1 (Exclusion of the open interval).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(G.\operatorname{Adj}\right)] (\forall v \in V,\; 0 < G.\operatorname{degree}\left(v\right)) \Rightarrow ((2 \le \operatorname{Fintype}.\operatorname{card}\left(V\right)) \Rightarrow (\neg (\exists S \in \operatorname{Finset}\left(V\right),\; \operatorname{NontrivialSplit}\left(S\right) \land \left((\forall T \in \operatorname{Finset}\left(V\right),\; (\operatorname{NontrivialSplit}\left(T\right)) \Rightarrow (\operatorname{rationalConductance}\left(G, S\right) \le \operatorname{rationalConductance}\left(G, T\right))) \land \left(\frac{2}{3} < \operatorname{rationalConductance}\left(G, S\right) \land \operatorname{rationalConductance}\left(G, S\right) < \frac{5}{7}\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Conductance/LowerInterval.no_attained_rational_min_in_open_gap` (`✓ std3`). ∎

*Resolves.* `Problems/bassan2026-conductance-lower-interval` (proved) by `D5/S3/Combinatorics/Graph/Conductance/LowerInterval.no_attained_rational_min_in_open_gap`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bassan2026-conductance-lower-interval","declaration_gid":"D5/S3/Combinatorics/Graph/Conductance/LowerInterval.no_attained_rational_min_in_open_gap","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Michal Bassan; Dániel G. Simon; Fiona Skerman; Sam Spiro (2026). *What are the Possible Values of the Conductance of a Graph?*. DOI: [10.48550/arXiv.2612.13221](https://doi.org/10.48550/arXiv.2612.13221). URL: <https://arxiv.org/abs/2612.13221v1>.

*Commentary.*

Michal Bassan, Dániel G. Simon, Fiona Skerman, and Sam Spiro ask about two intervals in §1, Question 1.7, p. 4 of arXiv:2612.13221v1. This theorem treats the lower interval (2/3, 5/7). A nontrivial split has two nonempty sides. Its rational conductance is the number of crossing edges divided by the smaller degree sum. The cut S must attain the minimum over all nontrivial splits. At least two vertices ensure such splits exist, and positive degrees ensure positive denominators.

A connected component gives a zero cut in a disconnected graph. For connected graphs, the proof lifts cuts from the graph obtained by deleting a leaf and handles stars and the exceptional cores separately. At minimum degree at least two, the absence of a cut of conductance at most 2/3 gives a density bound from an ordering with connected prefixes and suffixes at the half-volume pivot.

Weighted rounding starts from labels of one half, preserves the half-volume constraint during pair rounding, and uses the variance of the remaining fractional labels to bound the cost of producing a cut. It gives a cut of conductance at most 2/3 when twice the edge count is at least four times the maximum degree plus three times one less than the clique number. When that inequality fails at order at least seven, the density bound gives a finite range of degree profiles. The certificate groups vertices by clique membership and adjacency to a maximum-degree vertex, and the graph correspondence turns the certified prefixes into a cut.

The remaining graphs are stars, triangles, five-cliques with one edge removed, and five-cliques. Their respective minima are 1, 1, 5/7, and 3/4.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Conductance/LowerInterval.no_attained_rational_min_in_open_gap`
