# Order profile of four-site ornaments

## Abstract

Original four-site ornaments first exist at order thirteen and need fourteen internal arcs there. At every larger order, the minimum is thirteen.

**Theorem 1.1 (The exact order profile).**

$$(\forall W \in Type,\; \forall V \in Type,\; [\operatorname{Fintype}\left(W\right)] [\operatorname{Fintype}\left(V\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \implies \operatorname{UnshiftedAttachment}\left(4, G, g, H, h\right) \implies 13 \le \operatorname{Fintype}.\operatorname{card}\left(W\right) \land \operatorname{ite}\left(\operatorname{Fintype}.\operatorname{card}\left(W\right) = 13, 14, 13\right) \le \operatorname{edgeCount}\left(H\right)) \land (\forall k \in Nat,\; 13 \le k \implies \exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(k\right)\right),\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(5\right)\right), ((i: \operatorname{Fin}\left(5\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1)\right) \land \operatorname{UnshiftedAttachment}\left(4, \operatorname{edgeless}\left(\operatorname{Fin}\left(5\right)\right), ((i: \operatorname{Fin}\left(5\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, ((i: \operatorname{Fin}\left(k\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 6)\right) \land \operatorname{edgeCount}\left(H\right) = \operatorname{ite}\left(k = 13, 14, 13\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile.four_sites_order_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The base is any finite oriented DDM digraph with consecutive labels 1 through n. In the original unshifted join the ornament uses the full interval from n + 1 through n + k. Internal weights are incoming neighbor-label sums minus outgoing neighbor-label sums. At each occupied base label the positive and negative classes have equal label sums. The minimized count includes the internal ornament arcs. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>

Each occupied site needs at least three active labels. A three-vertex site has two labels whose sum is the third. If all four sites are triples, the smallest possible sum of the eight summands must fit beneath the largest possible sum of the four singleton labels. This gives 2n + 21 ≤ 2k, impossible through order fourteen since n ≥ 4. At order fourteen, if every vertex had nonzero internal weight, their labels would sum to the odd total 14n + 105, whereas each site's label sum is even. Thus through order fourteen any attachment has thirteen active labels in three triples and a quartet. The three-triple sum bound gives n + 8 ≤ k.

At order thirteen the total label sum 13n + 91 must be even. Together with 4 ≤ n ≤ 5 this gives n = 5. The packing bound is tight. The summands are 6 through 11, the three singleton labels are 16 through 18, and the quartet balances 12 + 15 against 13 + 14.

Every active vertex has an incoming and an outgoing internal arc. Thirteen arcs would give one of each at every vertex, so the successor map would be a permutation and the sum of its internal weights would be zero. There are two label packings and 192 signed weight profiles after fixing the sign at label 12 by global reversal. For each profile the kernel checks that at least one of labels 18, 17, 8, and 7 has no possible starting arc whose next twelve steps stay in the label interval and avoid loops and immediate backtracking. The recursion subtracts the current weight from the predecessor label to obtain the successor label.

Both minima use the edgeless base labeled 1 through 5. At order thirteen take the arcs 6→10, 7→16, 8→11, 9→10, 10→14, 11→6, 12→15, 13→17, 14→13, 15→9, 16→8, 17→18, 18→7, and 18→12. At order fourteen take cycles (6, 9, 7, 12, 10, 8), (11, 14, 13, 16), and (15, 18, 19), with label 17 isolated. Higher orders append isolated vertices with the next consecutive labels. The universal thirteen-arc bound applies at every order.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile.four_sites_order_profile`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion](TwelveArcExclusion.md)
