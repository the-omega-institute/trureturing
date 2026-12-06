# Minimum order of a three-site weighted ornament

## Abstract

The smallest order of an unshifted weighted ornament with three occupied sites is eleven.

**Theorem 1.1 (Eleven vertices are necessary).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{UnshiftedAttachment}\left(3, G, g, H, h\right) \Rightarrow 11 \le \operatorname{Fintype}.\operatorname{card}\left(W\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder.eleven_le_ornament_order` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-weighted-three-site-minimum-order` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder.eleven_le_ornament_order`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-weighted-three-site-minimum-order","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder.eleven_le_ornament_order","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let n be the order of an arbitrary finite oriented DDM base. The base labels run from 1 through n and the ornament uses the next consecutive labels. The unshifted weighted join uses exactly three distinct base vertices as endpoints of cross arcs. At each occupied site the positive and negative ornament label sums agree. Each occupied site therefore needs at least three distinct positive labels. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5>

With at most ten ornament vertices there must be nine or ten nonzero internal weights. With nine, the three sites each give an additive triple. Across the triples the six distinct summand labels total at least 6n + 21, while the three distinct singleton labels total at most 3n + 27. Equality of the sums forces n ≤ 2, whereas three occupied sites force n ≥ 3. The stronger eleven-label classification used in the proof already forces the six summands to be the six smallest labels.

With ten nonzero weights, all ten ornament labels participate. Site balance makes their total even, but the ten consecutive labels sum to 10n + 55, which is odd. Thus the three-site cases of Question 1.11 at orders one through ten have no feasible unshifted weighted ornament. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>

The construction in DDMOGWeightedThreeSites.minimum_ten attains order eleven with ten internal arcs on an edgeless base of order three. <https://github.com/the-omega-institute/trureturing/pull/40607>

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder.eleven_le_ornament_order`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification](../DDMOGThreeNodeOrnaments/Classification.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites](../DDMOGWeightedThreeSites.md)
