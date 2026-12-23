# Minimum length for three-cycle six-node ornaments

## Abstract

Three directed cycles have attained minimum common length seven with six attachment nodes.

**Theorem 1.1 (Three directed cycles with six attachment nodes).**

$$\left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(\operatorname{Fintype}.\operatorname{card}\left(V\right) = 7 \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, 7\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(6, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, 7\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(6, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, L\right), h\right)\right)\right) \Rightarrow \left(6 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 7 \le L\right)\right)\right)\right)\right) \land \left(\exists G \in \operatorname{Digraph}\left(\operatorname{Fin}\left(7\right)\right),\; \exists g \in \operatorname{Fin}\left(7\right) \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, 7\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(6, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, 7\right), h\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles.threeCycles_sixNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-six-node-three-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles.threeCycles_sixNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-six-node-three-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles.threeCycles_sixNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 3, s = 6 case of Question 1.10 in arXiv:2611.10196v1. The base is a finite oriented digraph G of order n with its specified consecutive DDM labeling g. The ornament consists of three disjoint simple directed cycles of common length L at least three. The labeling h uses the integers n+1 through n+3L once each. The unshifted weighted sum retains the internal arcs and labels of the base and the ornament. The join is oriented, its combined labeling is DDM, and exactly six distinct base vertices meet a cross arc. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

At each cycle vertex, the predecessor label minus the successor label gives a nonzero internal weight. A positive weight sends a cross arc to the base vertex labeled by its magnitude. A negative weight receives a cross arc from that base vertex. The six distinct magnitudes lie in 1 through n, so n is at least six. Each magnitude class balances its positive and negative label sums. With distinct positive labels, this requires at least three cycle vertices per class, giving 3L at least 18. Balance makes the total ornament label sum even, whereas at L = 6 the sum is 18n + 171, which is odd. Thus L is at least seven.

At n = 7, take the cyclic rows (17,23,18,27,25,24,28), (13,21,20,14,26,19,22), and (8,16,11,12,15,9,10). The internal weights in row order are (5,-1,-4,-7,3,-3,7), (1,-7,7,-6,-5,4,6), and (-6,-3,4,-4,3,5,1). At magnitudes 1, 3, 4, 5, 6, and 7, each sign side sums to 23, 40, 30, 26, 22, and 48, respectively. The graph correspondence gives the same ornament labeling for every specified labeled oriented DDM base of order seven. With the edgeless base, the 21 cycle arcs and 21 cross arcs give zero weight at all 28 vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles.threeCycles_sixNode_minimum`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](DDMOGThreeNodeOrnaments/Classification.md)
