# Minimum arc count for eleven-vertex three-site ornaments

## Abstract

An eleven-vertex ornament attached at three sites needs ten internal arcs, and ten suffice.

**Theorem 1.1 (Lower bound for arbitrary finite bases and ornaments).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) = 11 \land \operatorname{UnshiftedAttachment}\left(3, G, g, H, h\right)\right)\right) \Rightarrow 10 \le \operatorname{edgeCount}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.edgeCount_ge_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The base carries a consecutive difference distance magic labeling. The ornament uses every label from n + 1 through n + 11, where n is the base order. Each nonzero internal weight gives one cross arc at the base label of its magnitude. Positive weights send arcs to the base and negative weights receive arcs from it. The unshifted join is oriented and uses exactly three distinct base vertices as endpoints of cross arcs. <https://arxiv.org/html/2606.16001v3#S4> <https://arxiv.org/html/2611.10196v1>

At every occupied site, the positive and negative ornament label sums agree. The labels are positive and distinct, so each site uses at least three vertices. A nonzero-weight vertex needs both an incoming and an outgoing arc. With only one direction present, the weight magnitude would exceed the base order. With at most nine arcs, there are exactly nine nonzero-weight vertices, each with one incoming and one outgoing arc. All other vertices are isolated.

The active vertices split into three balanced triples. In each triple the two smaller labels sum to the largest. The six smallest available labels have sum 6n + 21 and the three largest have sum 3n + 30. Balance forces n ≤ 3, and three occupied sites force n ≥ 3. Equality forces active labels 4 through 9 and 12 through 14. The label-preserving reindexing transports the attachment to a successor permutation on these labels, with labels 10 and 11 isolated. The complete finite search excludes it.

**Theorem 1.2 (Attained minimum over all internal arc counts).**

$$\operatorname{IsLeast}\left(\{m : Nat \mid \exists V \in Type,\; \exists W \in Type,\; \exists \operatorname{Fintype}\left(V\right) , \exists \operatorname{Fintype}\left(W\right) , \exists G \in \operatorname{Digraph}\left(V\right),\; \exists g \in V \to Int,\; \exists H \in \operatorname{Digraph}\left(W\right),\; \exists h \in W \to Int,\; \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) = 11 \land \operatorname{UnshiftedAttachment}\left(3, G, g, H, h\right)\right)\right) \land \operatorname{edgeCount}\left(H\right) = m\}, 10\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.minimum_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The feasible set ranges over all finite consecutively DDM-labeled bases and all eleven-vertex ornaments that attach at three sites by the unshifted weighted join. The ten-arc attachment on the edgeless base labeled 1, 2 and 3 puts ten in this set. The arbitrary-graph lower bound proves it is least.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.edgeCount_ge_ten`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.minimum_ten`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion](DDMOGWeightedThreeSites/NineArcExclusion.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/TenArcWitness](DDMOGWeightedThreeSites/TenArcWitness.md)
