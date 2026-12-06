# Nine-arc threshold for three-site weighted ornaments

## Abstract

An unshifted three-site weighted ornament of order at most twelve needs at least ten internal arcs. The minimum internal arc count of an unshifted three-site weighted ornament is ten at order twelve and nine at every order from thirteen onward.

**Theorem 1.1 (Exact minima at order twelve and from order thirteen).**

$$\left(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3, G, g, H, h\right) \Rightarrow \left(9 \le \operatorname{edgeCount}\left(H\right) \land \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) \le 12 \Rightarrow 10 \le \operatorname{edgeCount}\left(H\right)\right)\right)\right)\right) \land \left(\left(\exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(12\right)\right),\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), ((i: \operatorname{Fin}\left(3\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1)\right) \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3, \operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), ((i: \operatorname{Fin}\left(3\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, ((i: \operatorname{Fin}\left(12\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 4)\right) \land \operatorname{edgeCount}\left(H\right) = 10\right)\right) \land \left(\forall k \in Nat,\; 13 \le k \Rightarrow \left(\exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(k\right)\right),\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), ((i: \operatorname{Fin}\left(3\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1)\right) \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(3, \operatorname{edgeless}\left(\operatorname{Fin}\left(3\right)\right), ((i: \operatorname{Fin}\left(3\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 1), H, ((i: \operatorname{Fin}\left(k\right)) \mapsto \operatorname{Int}.\operatorname{ofNat}\left(\operatorname{Fin}.\operatorname{val}\left(i\right)\right) + 4)\right) \land \operatorname{edgeCount}\left(H\right) = 9\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.threeSites_nine_arc_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The finite base is a DDM digraph with its specified consecutive labeling. The unshifted attachment assigns the next consecutive labels to the ornament and has exactly three occupied base sites. Internal weights are incoming minus outgoing neighbor-label sums. The count includes arcs within the ornament. <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11> <https://github.com/the-omega-institute/trureturing/issues/40610>

Each nonzero internal weight has magnitude at most the base order. Since every ornament label exceeds that order, a nonzero-weight vertex has both an incoming and an outgoing arc. The balance of the two signs at each occupied site requires at least three vertices at its magnitude. With nine arcs these nine vertices have one predecessor and one successor each, and every other vertex is isolated.

At each magnitude the two same-sign labels sum to the unique opposite-sign label. Through order twelve the six distinct summands have sum at least 6n + 21, and the three distinct singleton labels have sum at most 3n + 33, where n is the base order. Equality of the sums and the three distinct occupied sites restrict n to 3 or 4. The checker lists all disjoint additive triples, applies both signs and all distinct magnitudes, and tests compatible predecessor and successor rows. The kernel replays 624 signed assignments for n = 3 and 384 for n = 4.

The frozen order-eleven minimum is ten, proved in D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites.minimum_ten. Extend its attaining construction by the isolated label 15. Over the edgeless base labeled 1, 2, 3, the ornament arcs are 4→5, 4→8, 5→6, 6→8, 7→14, 8→13, 9→12, 12→7, 13→9 and 14→4. Labels 10, 11 and 15 are isolated. The weights on labels 4 through 15 are (1, −2, −3, −2, −3, 1, 0, 0, 2, −1, 3, 0). The equal positive and negative label sums at sites 1, 2 and 3 are respectively 13, 12 and 14. The ten arcs attain the arbitrary-base lower bound at order twelve. <https://github.com/the-omega-institute/trureturing/pull/40607> <https://github.com/the-omega-institute/trureturing/issues/40610#issuecomment-7450983511>

Over the edgeless base labeled 1, 2, 3, direct the cycles in the order 4→5→7→4 and 8→15→9→13→11→16→8. On labels 4 through 16 the weights are (2, −3, 0, 1, 1, 2, 0, −3, 0, −2, 0, −1, 3). The positive and negative label sums at the three sites are respectively 15, 13, and 16. Labels 6, 10, 12, and 14 are isolated, as are all labels above 16 in each larger ornament.

**Definition 1.2 (Transport of ornament arcs by an embedding).**

$$\forall m \in Nat,\; \forall k \in Nat,\; \forall H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(m\right)\right),\; \forall e \in \operatorname{Function}.\operatorname{Embedding}\left(\operatorname{Fin}\left(m\right), \operatorname{Fin}\left(k\right)\right),\; \forall u \in \operatorname{Fin}\left(k\right),\; \forall v \in \operatorname{Fin}\left(k\right),\; \operatorname{Digraph}.\operatorname{Adj}\left(\operatorname{pad}\left(H, e\right), u, v\right) \Leftrightarrow \left(\exists i \in \operatorname{Fin}\left(m\right),\; \exists j \in \operatorname{Fin}\left(m\right),\; \operatorname{Digraph}.\operatorname{Adj}\left(H, i, j\right) \land \left(e\left(i\right) = u \land e\left(j\right) = v\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.pad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The embedded vertices carry the original arcs. Vertices outside the image of the embedding are isolated.

**Theorem 1.3 (Consecutive padding preserves attachment and arc count).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall s \in Nat,\; \forall m \in Nat,\; \forall k \in Nat,\; \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(m\right)\right),\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, H, \operatorname{CoreData}.\operatorname{label}\left(\operatorname{Fintype}.\operatorname{card}\left(V\right)\right)\right) \Rightarrow \left(\forall hk \in m \le k,\; \operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(s, G, g, \operatorname{pad}\left(H, \operatorname{Fin}.\operatorname{castLEEmb}\left(hk\right)\right), \operatorname{CoreData}.\operatorname{label}\left(\operatorname{Fintype}.\operatorname{card}\left(V\right)\right)\right) \land \operatorname{edgeCount}\left(\operatorname{pad}\left(H, \operatorname{Fin}.\operatorname{castLEEmb}\left(hk\right)\right)\right) = \operatorname{edgeCount}\left(H\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.pad_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The initial-segment embedding preserves each old consecutive label. The larger ornament has the same occupied sites and the same number of internal arcs.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.pad`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.pad_attachment`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Threshold.threeSites_nine_arc_threshold`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites](../DDMOGWeightedThreeSites.md)
