# Eventual minimum for four-site weighted ornaments

## Abstract

The minimum internal arc count of a four-site ornament is thirteen at every order at least thirty.

**Theorem 1.1 (Attainment of thirteen internal arcs).**

$$(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \implies \operatorname{UnshiftedAttachment}\left(4, G, g, H, h\right) \implies 13 \le \operatorname{edgeCount}\left(H\right)) \land (\forall k \in Nat,\; 30 \le k \implies \exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(k\right)\right),\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(6\right)\right), ((i: \operatorname{Fin}\left(6\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1)\right) \land \operatorname{UnshiftedAttachment}\left(4, \operatorname{edgeless}\left(\operatorname{Fin}\left(6\right)\right), ((i: \operatorname{Fin}\left(6\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, ((i: \operatorname{Fin}\left(k\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 7)\right) \land \operatorname{edgeCount}\left(H\right) = 13)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/Attainment.four_sites_eventual_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

In Definition 1.5 the finite oriented base retains its consecutive DDM labels from 1 through n, and the ornament uses every label from n + 1 through n + k. A positive internal weight directs an arc to the base label of that magnitude, and a negative weight directs an arc from that base label. The count in Question 1.11 concerns arcs internal to the ornament. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>

Use the edgeless base with labels 1 through 6. Doubling the labels of the three-site triangle and hexagon doubles their predecessor-minus-successor weights. This gives the cycles (8, 10, 14) and (16, 30, 18, 26, 22, 32), with weights (4, −6, 2) and (2, −2, 4, −4, −6, 6) in cyclic order. Add the directed square (33, 35, 34, 36), with weights (1, −1, −1, 1).

The two sign classes balance at each occupied site. At site 1 the balance is 33 + 36 = 35 + 34. At sites 2, 4, and 6 the balances are 14 + 16 = 30, 8 + 18 = 26, and 32 = 10 + 22, respectively. Every other label in the interval from 7 through 6 + k belongs to an isolated vertex. The last active label is 36, so the same thirteen arcs give an attachment at every order k ≥ 30.

The universal bound in four_sites_thirteen_le applies to every finite consecutively DDM-labeled base and every original unshifted four-site attachment. The construction attains that bound on the fixed six-vertex base.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/Attainment.four_sites_eventual_minimum`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion](TwelveArcExclusion.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled](../DDMOGWeightedThreeSites/Scaled.md)
