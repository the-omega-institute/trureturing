# Eventual arc minima for site counts divisible by three

## Abstract

Every site of an original unshifted weighted ornament requires at least three internal arcs. At positive multiples of three sites, dilated disjoint cycles attain this bound for all sufficiently large orders.

**Theorem 1.1 (Universal lower bound and attainment by dilation).**

$$\left(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall s \in Nat,\; \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, H, h\right) \Rightarrow 3 \times s \le \operatorname{edgeCount}\left(H\right)\right)\right) \land \left(\forall r \in Nat,\; \forall k \in Nat,\; 1 \le r \Rightarrow \left(13 \times (16 \times r - 15) \le k \Rightarrow \left(\exists W \in Type,\; \exists f \in \operatorname{Fintype}\left(W\right),\; \exists H \in \operatorname{Digraph}\left(W\right),\; \exists h \in W \to Int,\; \operatorname{Fintype}.\operatorname{card}\left(W\right) = k \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3 \times r, \operatorname{edgeless}\left(\operatorname{Fin}\left(3 \times (16 \times r - 15)\right)\right), ((i: \operatorname{Fin}\left(3 \times (16 \times r - 15)\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, h\right) \land \operatorname{edgeCount}\left(H\right) = 9 \times r\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-scaled-site-counts` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-scaled-site-counts","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

In the original unshifted weighted join, every nonzero internal ornament weight has magnitude equal to an occupied base label. At each occupied site the ornament label sums of the two signs agree. Positivity forces both signs to occur and distinctness rules out one vertex on each side. Thus s occupied sites require at least 3s nonzero-weight vertices. Each has an internal outgoing arc because a nonzero weight from incoming arcs alone would exceed the base order. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>

Take B = 16r - 15 and use the edgeless base labeled 1 through 3B. For each integer d from 15r - 14 through B, multiply the labels of the directed cycles (4, 5, 7) and (8, 15, 9, 13, 11, 16) by d. Their weights scale by d as well. The equalities 7 + 8 = 15, 4 + 9 = 13, and 5 + 11 = 16 give balance at the three magnitudes d, 2d, and 3d.

For positive coefficients at most 16, the product intervals for distinct coefficients are disjoint because 16(15r - 14) = 15B + 1. This separates both the active labels and the site magnitudes. The active labels lie between 3B + 1 and 16B. For k at least 13B, give each remaining label through 3B + k an isolated vertex. The high labels are then consecutive, the 3r sites balance, and the r copies contribute exactly 9r internal arcs.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold](Threshold.md)
