# Minimum length for three-cycle four-node ornaments

## Abstract

Three directed cycles have attained minimum common length five with four attachment nodes.

**Theorem 1.1 (Three directed cycles with four attachment nodes).**

$$\left(\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\left(\operatorname{Fintype}.\operatorname{card}\left(V\right) = 4 \Rightarrow \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, 5\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, 5\right), h\right)\right)\right) \land \left(\forall L \in Nat,\; \left(3 \le L \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, L\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, L\right), h\right)\right)\right) \Rightarrow \left(4 \le \operatorname{Fintype}.\operatorname{card}\left(V\right) \land 5 \le L\right)\right)\right)\right)\right) \land \left(\exists G \in \operatorname{Digraph}\left(\operatorname{Fin}\left(4\right)\right),\; \exists g \in \operatorname{Fin}\left(4\right) \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\exists h \in \operatorname{WeightedSum}.\operatorname{Positions}\left(3, 5\right) \to Int,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(4, G, g, \operatorname{WeightedSum}.\operatorname{cycles}\left(3, 5\right), h\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-four-node-three-cycles` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-four-node-three-cycles","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the p = 3, s = 4 case of Question 1.10 in arXiv:2611.10196v1. Take a finite oriented base G of order n with its specified consecutive DDM labeling g. The ornament consists of three vertex-disjoint directed cycles of a common length L at least three, disjoint from the base. Its labeling h bijects the cycle vertices with the integers n+1 through n+3L. The unshifted weighted sum retains the internal arcs and labels of both parts. The joined graph must be oriented, the combined labeling must be DDM, and exactly four base vertices must be incident to the ornament. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10>

An internal cycle weight is the predecessor label minus the successor label. A positive weight sends an arc to the base vertex labeled by its magnitude. A negative weight receives an arc from that vertex. These weights are nonzero because predecessor and successor are distinct and h is injective. The realized magnitudes lie in the base label interval from 1 to n, so four attachment nodes require n at least four. At each magnitude the two signed label sums agree, and distinct positive labels force at least three vertices in the class. Three triangles supply only nine vertices.

Three quadrilaterals supply twelve vertices, so each of the four classes would have three vertices. The twelve-vertex obstruction in DDMOGFourNodeOrnaments applies to any such balanced partition of the consecutive labels. The four singleton-side labels would have to sum to 6n+39. Each is at most n+12, forcing n at most four. At n = 4 their distinctness bounds their sum by 61, below the required 63.

At order four, add 4 to the cyclic offset rows (1,2,5,4,3), (6,13,7,10,9), and (8,14,11,12,15). They use every offset from 1 to 15 once. The support is exactly {1,2,3,4}, and the actual label sums on each sign are 17, 23, 18, and 32 at the respective magnitudes. The weighted sum therefore attaches the pentagons to every oriented DDM base with its specified labeling at order four. The edgeless base with labels 1 through 4 supplies an attaining base.

The two-cycle four-attachment minimum is eight. Corollary 2.9 of the preprint gives minimum length four for four cycles and four attachment nodes. <https://github.com/the-omega-institute/trureturing/pull/40118> <https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9>

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments](DDMOGFourNodeOrnaments.md)
