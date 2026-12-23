# Minimum length for five-cycle five-node ornaments

## Abstract

Five directed cycles have attained minimum common length four with five attachment nodes.

**Theorem 1.1 (Five directed cycles with five attachment nodes).**

$$\left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(5 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(5, 4\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(5, 4\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(5, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(5, L\right), h\right)\right)\right) \Rightarrow \left(5 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 4 \le L\right)\right)\right)\right)\right) \land \left(\operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left((\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(5\right)\right))\right)\right) \land \left(\operatorname{IsDDMLabeling}\left((\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(5\right)\right)), ((i: \operatorname{Fin}\left(5\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right)+1)\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(5, 4\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, (\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(5\right)\right)), ((i: \operatorname{Fin}\left(5\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right)+1), \operatorname{WeightedSum}.\operatorname{cycles}\left(5, 4\right), h\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles.fiveCycles_fiveNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-five-node-five-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles.fiveCycles_fiveNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-five-node-five-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles.fiveCycles_fiveNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 5, s = 5 case of Question 1.10 in arXiv:2611.10196v1. Take a finite oriented base G of order n with its specified consecutive DDM labeling g. The ornament is five vertex-disjoint directed cycles of common length L at least three, disjoint from the base. The cycle labeling h bijects their vertices with the integers n+1 through n+5L. The weighted sum at shift zero retains both original arc sets and both labelings. The joined graph is oriented, the combined labeling is DDM, and exactly five distinct base vertices are incident to cross arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

Internal cycle weights are predecessor labels minus successor labels. These weights are nonzero by injectivity and the distinctness of predecessor and successor. A positive weight sends an arc to the base vertex labeled by its magnitude. A negative weight receives an arc from that vertex. Exactly five magnitudes occur, all in 1 through n, so n is at least five. At each magnitude both sign sides have equal sums, and distinct positive labels force at least three vertices in the class.

Five triangles supply fifteen vertices, so every magnitude class would be a balanced triple. Its singleton-side label equals the sum of the other two. The five singleton-side labels are distinct and sum to at most 5n+65, using the five largest offsets. The total of all labels is twice that singleton sum and is also 15n+120, forcing n at most two.

For five squares, add n to the cyclic offset rows (1,2,5,4), (3,8,7,6), (9,10,14,13), (11,15,16,12), and (17,19,18,20). They use 1 through 20 exactly once. At magnitudes 1, 2, 3, 4, and 5 there are two vertices on each sign side. Their common offset sums are 37, 8, 25, 10, and 25, respectively. Adding n adds 2n to both sums at each magnitude. The attachment therefore works for every labeled oriented DDM base of order at least five.

The edgeless digraph on Fin 5 is labeled by i.val + 1. The same rows with n = 5 give the attaining labeling for this base.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles.fiveCycles_fiveNode_minimum`
