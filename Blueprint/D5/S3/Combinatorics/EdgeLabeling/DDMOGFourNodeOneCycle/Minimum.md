# Minimum length for one-cycle four-node ornaments

## Abstract

A single directed cycle has attained minimum length sixteen with four attachment nodes.

**Theorem 1.1 (One directed cycle with four attachment nodes).**

$$\left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(\operatorname{Fintype}.\operatorname{card}\left(V\right) = 4 \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(1, 16\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(1, 16\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(1, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(1, L\right), h\right)\right)\right) \Rightarrow \left(4 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 16 \le L\right)\right)\right)\right)\right) \land \left(\operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left((\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(4\right)\right))\right)\right) \land \left(\operatorname{IsDDMLabeling}\left((\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(4\right)\right)), ((i: \operatorname{Fin}\left(4\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right)+1)\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(1, 16\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, (\perp: \operatorname{Digraph}\left(\operatorname{Fin}\left(4\right)\right)), ((i: \operatorname{Fin}\left(4\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right)+1), \operatorname{WeightedSum}.\operatorname{cycles}\left(1, 16\right), h\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-four-node-one-cycle` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-four-node-one-cycle","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 1, s = 4 case of Question 1.10 in arXiv:2611.10196v1. Take a finite oriented base G of order n with its specified DDM labeling g by 1 through n. Label a disjoint directed cycle of length L at least three bijectively by n+1 through n+L. The unshifted weighted sum retains both internal arc sets and both labelings. The joined graph is oriented, the combined labeling is DDM, and exactly four distinct base vertices are incident to cross arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

Internal cycle weights are predecessor labels minus successor labels. They are nonzero by injectivity of the labeling. A positive weight sends an arc to the base vertex labeled by its magnitude, and a negative weight receives an arc from that vertex. The four magnitudes lie in 1 through n, giving n at least four. For each magnitude the positive and negative label sums agree, and distinct labels force at least three vertices in the magnitude class.

The balanced partition excludes lengths through twelve, and the odd total label sum excludes fourteen. At length thirteen the order bound and parity leave only base order five. At length fifteen, balance and the zero sum of internal cycle weights leave only base orders four, six and eight. The finite checker enumerates balanced covers and assignments of distinct signed magnitudes. The trace starts at offset one and tries each possible successor. At each step it subtracts the current vertex's weight from the predecessor offset to obtain the next offset, which must be unused. The check follows consecutive vertices along an open path. The completeness theorem shows that every feasible cyclic labeling passes this necessary check. The length-thirteen and length-fifteen certificates reject all the indicated orders.

At order four, add 4 to the cyclic offsets (1,14,2,15,5,12,4,16,6,13,8,11,7,9,3,10). The realized magnitudes are exactly 1, 2, 3 and 4. Their label sums on each sign side are 31, 37, 19 and 13, respectively. The weighted sum attaches this cycle to every oriented DDM base of order four with its specified labeling. The edgeless base labeled by 1 through 4 gives attainment.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum`
