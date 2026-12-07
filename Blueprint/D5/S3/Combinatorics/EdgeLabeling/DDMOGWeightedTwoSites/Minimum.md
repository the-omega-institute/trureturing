# Minimum for two-site weighted ornaments of order at least eight

## Abstract

The minimum internal arc count for two occupied attachment sites is eight at every ornament order of at least eight.

**Theorem 1.1 (The attained eight-arc minimum).**

$$\forall k \in Nat,\; 8 \le k \Rightarrow \left(\left(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) = k \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(2, G, g, H, h\right) \Rightarrow 8 \le \operatorname{edgeCount}\left(H\right)\right)\right)\right) \land \left(\exists g \in \operatorname{Fin}\left(2\right) \to Int,\; \exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(k\right)\right),\; \exists h \in \operatorname{Fin}\left(k\right) \to Int,\; \operatorname{IsDDMLabeling}\left(\operatorname{edgeless}\left(\operatorname{Fin}\left(2\right)\right), g\right) \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(2, \operatorname{edgeless}\left(\operatorname{Fin}\left(2\right)\right), g, H, h\right) \land \operatorname{edgeCount}\left(H\right) = 8\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum.twoSites_minimum_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let the finite base carry its specified DDM labeling. An ornament of order k uses the next k consecutive labels and attaches at exactly two base sites. Weights use incoming minus outgoing neighbor labels. At each occupied site, the positive and negative classes have equal label sums. Zero-weight vertices have no cross arcs. <https://arxiv.org/html/2606.16001v3#S4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5>

An internal arc budget of seven forces seven nonzero-weight vertices. Each has one predecessor and one successor. The positive and negative label-sum equalities and the degree constraints first exclude six active vertices. On the seven active vertices the support is a directed seven-cycle or a disjoint directed triangle and square. Up to one signed scale, the weights have coefficients 2, 2, −2, 1, −1, −1, −1.

In the seven-cycle, step-two label differences telescope to partial sums of the normalized weights. These seven sums include a repetition. Equivalently, the closed integer walk has total positive increment five, so it visits at most six distinct integers. In the triangle and square, the triangle coefficients sum to zero and the opposite square coefficients cancel. The triangle contains one coefficient 2. The other coefficient 2 is opposite −2 in the square. Their label difference has magnitude equal to the smaller site magnitude, and the balance at the larger site forces that difference to equal the triangle label of coefficient 2. Every ornament label exceeds the base order, which is at least the smaller site magnitude.

On the edgeless base labeled 1 and 2, the witness uses the arcs 3→6, 4→10, 5→3, 5→6, 6→10, 8→4, 8→5 and 10→8. Its weight vector on labels 3 through 10 is (−1, −2, −1, −2, 0, 1, 0, 2). The equal label sums at sites 1 and 2 are 8 and 10. All labels from 11 through k + 2 are isolated, preserving the weights and arc count.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum.twoSites_minimum_eight`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments](../DDMOGThreeNodeOrnaments.md)
