# Eventual arc minima for site counts divisible by three

## Abstract

Every site of an original unshifted weighted ornament requires at least three internal arcs. Dilated disjoint cycles attain this bound at positive multiples of three sites. The Lean weighted-join relation also has an edgeless zero-site boundary case.

**Theorem 1.1 (Universal lower bound and attainment by dilation).**

$$\left(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall s \in Nat,\; \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, H, h\right) \Rightarrow 3 \times s \le \operatorname{edgeCount}\left(H\right)\right)\right) \land \left(\left(\forall r \in Nat,\; \forall n \in Nat,\; \forall k \in Nat,\; 1 \le r \Rightarrow \left(3 \times (16 \times r - 15) \le n \Rightarrow \left(n < 4 \times (15 \times r - 14) \Rightarrow \left(16 \times (16 \times r - 15) \le n + k \Rightarrow \left(\exists W \in Type,\; \exists f \in \operatorname{Fintype}\left(W\right),\; \exists H \in \operatorname{Digraph}\left(W\right),\; \exists h \in W \to Int,\; \operatorname{Fintype}.\operatorname{card}\left(W, f\right) = k \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3 \times r, \operatorname{edgeless}\left(\operatorname{Fin}\left(n\right)\right), ((i: \operatorname{Fin}\left(n\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, h\right) \land \operatorname{edgeCount}\left(H\right) = 9 \times r\right)\right)\right)\right)\right)\right) \land \left(\forall n \in Nat,\; \forall k \in Nat,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(0, \operatorname{edgeless}\left(\operatorname{Fin}\left(n\right)\right), ((i: \operatorname{Fin}\left(n\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), \operatorname{edgeless}\left(\operatorname{Fin}\left(k\right)\right), ((i: \operatorname{Fin}\left(k\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + (\operatorname{Int}.\operatorname{ofNat}\left(n\right) + 1))\right) \land \operatorname{edgeCount}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(k\right)\right)\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-scaled-site-counts` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-scaled-site-counts","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

In the original unshifted weighted join, every nonzero internal ornament weight has magnitude equal to an occupied base label. At each occupied site the ornament label sums of the two signs agree. Positivity forces both signs to occur and distinctness rules out one vertex on each side. Thus s occupied sites require at least 3s nonzero-weight vertices. Each has an internal outgoing arc because a nonzero weight from incoming arcs alone would exceed the base order. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>

For r at least 1, put A = 15r - 14 and B = 16r - 15. For each integer d from A through B, multiply the labels of the directed cycles (4, 5, 7) and (8, 15, 9, 13, 11, 16) by d. Their weights scale by d as well. The equalities 7 + 8 = 15, 4 + 9 = 13, and 5 + 11 = 16 give balance at the three magnitudes d, 2d, and 3d.

For positive coefficients at most 16, the product intervals for distinct coefficients are disjoint because 16A = 15B + 1. This separates both the active labels and the site magnitudes. The site magnitudes are at most 3B, and the active labels lie between 4A and 16B. For any edgeless base of order n with 3B ≤ n < 4A and n + k ≥ 16B, place one isolate at each unused label in the ornament interval from n + 1 to n + k. The r copies contribute 9r internal arcs at exactly 3r sites.

The choice n = 3B recovers the witness for k ≥ 13B. The choice n = 4A - 1 meets the site bound because (4A - 1) - 3B = 12(r - 1). It gives the exact minimum 9r for every k ≥ 16B - (4A - 1) = 196r - 183. This sufficient order is lower than 13B by 12(r - 1).

The r = 0 clause is the edgeless boundary case of Lean's WeightedSum.UnshiftedAttachment relation, outside Question 1.11, which requires positive site count and ornament order. Consecutively label the edgeless base and ornament at any orders n and k. All internal weights vanish, so there are no occupied sites, cross arcs, or internal arcs.

**Definition 1.2 (Labels of the nine active vertices).**

$$\forall x \in \operatorname{Fin}\left(9\right),\; \operatorname{coreLabel}\left(x\right) = [4, 5, 7, 8, 15, 9, 13, 11, 16]\left(x\right)$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreLabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In cycle order, each active offset is labeled by CoreData.label for base order three.

**Definition 1.3 (Successor permutation on active vertices).**

$$\forall x \in \operatorname{Fin}\left(9\right),\; \operatorname{coreNext}\left(x\right) = [1, 2, 0, 4, 5, 6, 7, 8, 3]\left(x\right)$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreNext` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The permutation follows the directed triangle and hexagon in the active index order. Its inverse follows the same cycles in reverse.

**Theorem 1.4 (Bounds on active labels).**

$$\forall x \in \operatorname{Fin}\left(9\right),\; 4 \le \operatorname{coreLabel}\left(x\right) \land \operatorname{coreLabel}\left(x\right) \le 16$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreLabel_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each active label lies in the inclusive integer interval from four to sixteen.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreLabel`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreLabel_bounds`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.coreNext`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled.scaled_site_counts`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold](Threshold.md)
