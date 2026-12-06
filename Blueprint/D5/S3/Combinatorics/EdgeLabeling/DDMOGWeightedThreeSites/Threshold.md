# Nine-arc threshold for three-site weighted ornaments

## Abstract

Nine internal arcs first suffice at order thirteen among unshifted three-site weighted ornaments of order at least twelve.

**Theorem 1.1 (Exclusion at order twelve and attainment from order thirteen).**

$$\left(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3, G, g, H, h\right) \Rightarrow \left(9 \le \operatorname{edgeCount}\left(H\right) \land \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) = 12 \Rightarrow 10 \le \operatorname{edgeCount}\left(H\right)\right)\right)\right)\right) \land \left(\forall k \in Nat,\; 13 \le k \Rightarrow \left(\exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(k\right)\right),\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), ((i: \operatorname{Fin}\left(3\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1)\right) \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3, \operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), ((i: \operatorname{Fin}\left(3\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, ((i: \operatorname{Fin}\left(k\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 4)\right) \land \operatorname{edgeCount}\left(H\right) = 9\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.threeSites_nine_arc_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The finite base is a DDM digraph with its specified consecutive labeling. The unshifted attachment assigns the next consecutive labels to the ornament and has exactly three occupied base sites. Internal weights are incoming minus outgoing neighbor-label sums. The count includes arcs within the ornament. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11> <https://github.com/the-omega-institute/trureturing/issues/40610>

Each nonzero internal weight has magnitude at most the base order. Since every ornament label exceeds that order, a nonzero-weight vertex has both an incoming and an outgoing arc. The balance of the two signs at each occupied site requires at least three vertices at its magnitude. With nine arcs these nine vertices have one predecessor and one successor each, and every other vertex is isolated.

At each magnitude the two same-sign labels sum to the unique opposite-sign label. At order twelve the six distinct summands have sum at least 6n + 21, and the three distinct singleton labels have sum at most 3n + 33, where n is the base order. Equality of the sums and the three distinct occupied sites restrict n to 3 or 4. The checker lists all disjoint additive triples, applies both signs and all distinct magnitudes, and tests compatible predecessor and successor rows. The kernel replays 624 signed assignments for n = 3 and 384 for n = 4.

Over the edgeless base labeled 1, 2, 3, direct the cycles in the order 4→5→7→4 and 8→15→9→13→11→16→8. On labels 4 through 16 the weights are (2, −3, 0, 1, 1, 2, 0, −3, 0, −2, 0, −1, 3). The positive and negative label sums at the three sites are respectively 15, 13, and 16. Labels 6, 10, 12, and 14 are isolated, as are all labels above 16 in each larger ornament.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.threeSites_nine_arc_threshold`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments](../DDMOGThreeNodeOrnaments.md)
