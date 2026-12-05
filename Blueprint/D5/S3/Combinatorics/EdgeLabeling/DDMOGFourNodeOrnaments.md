# Minimum length for two-cycle four-node ornaments

## Abstract

The least common length for two directed cycles with four attachment nodes.

**Theorem 1.1 (Two directed cycles with four attachment nodes).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(4 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(2, 8\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(2, 8\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(2, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(2, L\right), h\right)\right)\right) \Rightarrow \left(4 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 8 \le L\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-four-node-two-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-four-node-two-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Fix a finite oriented base G and a DDM labeling g, and let n be its order. The attachment predicate means that two disjoint directed L-cycles admit a bijective labeling onto the integers from n+1 through n+2L that makes their unshifted weighted sum with G a DDMOG with exactly four incident base vertices. The sum retains the arcs and labels of G. This is the p = 2, s = 4 case of Question 1.10. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

For each cycle vertex, its predecessor label minus its successor label is its internal weight. A positive weight sends an arc to the base vertex with that magnitude as its label, and a negative weight receives an arc from that base vertex. The four magnitudes lie between 1 and n, so n is at least four. The two signed label sums must agree at each magnitude. Each magnitude therefore needs at least three vertices, giving L at least six.

At length six, each magnitude group has three vertices. Its singleton sign side has half the group's total label sum. The four singleton labels must sum to 6n+39. Since each is at most n+12, this forces n at most four. At n = 4 the four distinct singleton labels sum to at most 61, below the required 63. At length seven the total label sum is 14n+105, which is odd, whereas sign balance forces it to be even.

At length eight the consecutive offsets run in cyclic order (1,8,3,6,2,7,5,4) and (12,13,15,10,14,11,16,9). Their absolute weights have support {1,2,3,4}. Each magnitude occurs twice per sign and has equal offset sums for both signs. Adding n to every offset preserves the weights and signed balance. For every n at least four, the four magnitudes locate four distinct vertices of the fixed base. <https://github.com/the-omega-institute/trureturing/issues/40063>

Corollary 2.9 of the preprint gives common length four as the minimum for p = 4 and s = 4. <https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9>

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](DDMOGThreeNodeOrnaments/Classification.md)
