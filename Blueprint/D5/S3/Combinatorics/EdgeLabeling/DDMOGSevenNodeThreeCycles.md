# Minimum length for three-cycle seven-node ornaments

## Abstract

Three directed cycles have attained minimum common length eight with seven attachment nodes.

**Theorem 1.1 (Three directed cycles with seven attachment nodes).**

$$\left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(\left(\operatorname{Fintype}.\operatorname{card}\left(V\right) = 8 \lor \operatorname{Fintype}.\operatorname{card}\left(V\right) = 9\right) \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, 8\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(7, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, 8\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(7, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, L\right), h\right)\right)\right) \Rightarrow \left(7 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 8 \le L\right)\right)\right)\right)\right) \land \left(\exists G \in \operatorname{Digraph}\left(\operatorname{Fin}\left(8\right)\right),\; \exists g \in \operatorname{Fin}\left(8\right) \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, 8\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(7, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, 8\right), h\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-seven-node-three-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-seven-node-three-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 3, s = 7 case of Question 1.10 in arXiv:2611.10196v1. The base is a finite oriented digraph G of order n with its specified consecutive DDM labeling g. The ornament consists of three disjoint simple directed cycles of common length L at least three. The labeling h uses the integers n+1 through n+3L once each. The unshifted weighted sum retains the internal arcs and labels of the base and the ornament. The join is oriented, its combined labeling is DDM, and exactly seven distinct base vertices meet a cross arc. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

At each cycle vertex, the predecessor label minus the successor label gives a nonzero internal weight. A positive weight sends a cross arc to the base vertex labeled by its magnitude. A negative weight receives a cross arc from that base vertex. The seven distinct magnitudes lie in 1 through n, so n is at least seven. Each magnitude class balances its positive and negative label sums. Distinct positive labels force at least three labels per class, so 3L is at least 21. At L = 7 all classes are triples, each of total label sum twice its singleton-side label. These seven labels are distinct, and the seven largest labels have sum 7n + 126. The total label sum 21n + 231 exceeds 2(7n + 126) for n at least seven. Thus L is at least eight.

At n = 8 the cyclic rows are (9,24,13,32,18,26,11,28), (10,29,17,31,12,25,15,21), and (14,20,19,27,16,30,22,23). At magnitudes 2 through 8 the equal sign-side sums, in order, are 28, 41, 24, 52, 30, 48, and 23.

At n = 9 the cyclic rows are (10,11,19,20,13,15,16,18), (12,25,17,31,14,24,21,30), and (22,28,23,32,27,33,26,29). At magnitudes 1, 3, 4, 5, 6, 7, and 9 the equal sign-side sums, in order, are 55, 31, 55, 25, 38, 24, and 30.

Each table applies to every specified labeled oriented DDM base of its order. With either edgeless base the join has 24 cycle arcs and 24 cross arcs, with zero weight at every vertex. Attainment at length eight for base order seven remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum`
