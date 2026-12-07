# Minimum internal arc count for five-site ornaments

## Abstract

Original five-site ornaments have minimum sixteen internal arcs at orders eighteen through twenty and fifteen at every larger order.

**Theorem 1.1 (Universal bounds and sharp attainment from order eighteen).**

$$(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \implies \operatorname{UnshiftedAttachment}\left(5, G, g, H, h\right) \implies 15 \le \operatorname{edgeCount}\left(H\right) \land (\operatorname{Fintype}.\operatorname{card}\left(W\right) \le 20 \implies 16 \le \operatorname{edgeCount}\left(H\right))) \land (\forall k \in Nat,\; 18 \le k \implies \exists n \in Nat,\; \exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(k\right)\right),\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(n\right)\right), ((i: \operatorname{Fin}\left(n\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1)\right) \land \operatorname{UnshiftedAttachment}\left(5, \operatorname{edgeless}\left(\operatorname{Fin}\left(n\right)\right), ((i: \operatorname{Fin}\left(n\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, ((i: \operatorname{Fin}\left(k\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + (n + 1))\right) \land (k \le 20 \implies \operatorname{edgeCount}\left(H\right) = 16) \land (21 \le k \implies \operatorname{edgeCount}\left(H\right) = 15))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile.five_sites_order_profile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The base is a consecutively labeled DDM digraph of order n, and the original unshifted join uses labels n + 1 through n + k on the ornament. The weight at each ornament vertex is the sum of incoming neighbor labels minus the sum of outgoing neighbor labels. The occupied base labels are the nonzero absolute values of these weights. At each site the two opposite sign classes have equal sums of ornament labels. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11>

Each occupied site needs at least three distinct labels. Every nonzero-weight vertex has an incoming and an outgoing internal arc, since a single internal neighbor contributes more than n on its side. With fifteen arcs the fifteen active vertices therefore have exactly one incoming and one outgoing arc each. The successor is a permutation and the five sites are triples. Each triple has two labels of weight s whose sum is the third label, of weight −s.

The total weight of the permutation is zero, so the five signed majority weights sum to zero. For n = 5 their magnitudes are 1 through 5, which have odd sum. Also, the ten summand labels sum to at least 10n + 55, and the five singleton labels sum to at most 5(n + k) − 10. The two sums are equal, giving k ≥ n + 13. Through order twenty this leaves (n, k) equal to (6, 19), (6, 20), or (7, 20).

The finite check enumerates equal-sum label sets and all pairings that partition them into additive triples. It assigns distinct signed magnitudes with sum zero, determining the final sign and magnitude from the preceding entries. In a successor permutation, every active label must admit an initial successor whose forced trace stays on active labels and avoids loops and immediate reversals. The recurrence subtracts the current weight from the predecessor label. For each candidate, some active label has no trace of twelve steps.

At order eighteen the edgeless base uses labels 1 through 5. Take the internal arcs 6→15, 7→10, 7→14, 8→11, 9→22, 10→12, 11→13, 12→6, 13→14, 14→21, 15→8, 19→20, 20→23, 21→9, 22→7, and 23→19. At order twenty-one the edgeless base uses labels 1 through 6. Take the directed cycles (7, 26, 9, 20, 8, 24, 14, 27, 10, 25) and (11, 19, 15, 13, 16). Unlisted ornament labels are isolated. Appending isolated vertices with the next consecutive ornament labels preserves the original attachment and the count.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFiveSites/OrderProfile.five_sites_order_profile`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile](../DDMOGWeightedFourSites/OrderProfile.md)
