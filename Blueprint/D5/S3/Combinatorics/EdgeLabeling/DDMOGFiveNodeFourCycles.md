# Minimum length for four-cycle five-node ornaments

## Abstract

Four directed cycles have attained minimum common length five with five attachment nodes.

**Theorem 1.1 (Four directed cycles with five attachment nodes).**

$$\left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(5 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(4, 5\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(4, 5\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(4, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(4, L\right), h\right)\right)\right) \Rightarrow \left(5 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 5 \le L\right)\right)\right)\right)\right) \land \left(\operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left((\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(5\right)\right))\right)\right) \land \left(\operatorname{IsDDMLabeling}\left((\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(5\right)\right)), ((i: \operatorname{Fin}\left(5\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right)+1)\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(4, 5\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(5, (\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(5\right)\right)), ((i: \operatorname{Fin}\left(5\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right)+1), \operatorname{WeightedSum}.\operatorname{cycles}\left(4, 5\right), h\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-five-node-four-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-five-node-four-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 4, s = 5 case of Question 1.10 in arXiv:2611.10196v1. Take a finite oriented base G of order n with its specified consecutive DDM labeling g. The ornament is four vertex-disjoint directed cycles of common length L at least three, disjoint from the base. The cycle labeling h bijects their vertices with the integers n+1 through n+4L. The weighted sum at shift zero retains both original arc sets and both labelings. The joined graph is oriented, the combined labeling is DDM, and exactly five distinct base vertices are incident to cross arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

Internal cycle weights are predecessor labels minus successor labels. These weights are nonzero because the predecessor and successor have distinct labels. A positive weight sends an arc to the base vertex labeled by its magnitude. A negative weight receives an arc from that vertex. Exactly five magnitudes occur in 1 through n, so n is at least five. The sign sides at each magnitude have equal label sums. Positivity and distinctness force at least three vertices in each class, so four triangles supplying twelve vertices cannot realize five classes.

In a directed square, moving to the opposite position swaps predecessor and successor and reverses the internal weight. This involution matches the positive and negative sides at each magnitude across the four squares. Every balanced class therefore has even size and at least four vertices. Five such classes require at least twenty vertices, while four squares supply sixteen.

For four pentagons, add n to the cyclic offset rows (1,3,2,6,4), (5,10,9,8,14), (7,13,12,11,16), and (15,19,18,20,17). They use 1 through 20 exactly once. At each magnitude from 1 through 5, each sign side contains two vertices and has offset sum 21. Adding n increases both sums by 2n. This labeling works for every labeled oriented DDM base of order at least five.

The edgeless digraph on Fin 5 has consecutive DDM labeling i.val + 1. Using the same offsets with n = 5 gives an attaining attachment on this base.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum`
