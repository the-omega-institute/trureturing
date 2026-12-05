# Minimum for two-site weighted ornaments through order seven

## Abstract

Two attachment sites require seven ornament vertices and nine internal arcs through order seven.

**Theorem 1.1 (Infeasibility through order six and an attained nine-arc minimum at order seven).**

$$\left(\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{Digraph}\left(V\right),\; \forall g \in V \to Int,\; \forall H \in \operatorname{Digraph}\left(W\right),\; \forall h \in W \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \Rightarrow \left(\operatorname{IsDDMLabeling}\left(G, g\right) \Rightarrow \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) \le 7 \Rightarrow \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(2, G, g, H, h\right) \Rightarrow \left(\operatorname{Fintype}.\operatorname{card}\left(W\right) = 7 \land 9 \le \operatorname{edgeCount}\left(H\right)\right)\right)\right)\right)\right) \land \left(\exists G \in \operatorname{Digraph}\left(\operatorname{Fin}\left(2\right)\right),\; \exists g \in \operatorname{Fin}\left(2\right) \to Int,\; \exists H \in \operatorname{Digraph}\left(\operatorname{Fin}\left(7\right)\right),\; \exists h \in \operatorname{Fin}\left(7\right) \to Int,\; \operatorname{Std}.\operatorname{Asymm}\left(\operatorname{Digraph}.\operatorname{Adj}\left(G\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(G, g\right) \land \left(\operatorname{WeightedSum}.\operatorname{UnshiftedAttachment}\left(2, G, g, H, h\right) \land \operatorname{edgeCount}\left(H\right) = 9\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites.twoSites_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

This is the two-site case through order seven of the sparsest ornament question in §4. The base is finite and oriented with a specified consecutive DDM labeling. The ornament uses each label from n + 1 through n + k once, where n is the base order and k the ornament order. Its internal weight is the incoming neighbor label sum minus the outgoing neighbor label sum. A positive weight sends one arc to its base label, a negative weight receives one arc from its magnitude, and zero gives no cross arc. Exactly two distinct base labels meet a cross arc. Isolated ornament vertices are allowed. <https://arxiv.org/html/2606.16001v3#S4> <https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4>

At either active site the positive and negative classes have equal label sums. The labels are distinct and positive, so each site uses at least three labels. The two sites have disjoint classes. At order six both classes would be triples with even total label sums, but the sum of the six consecutive labels is 6n + 21. At order seven there is a triple in which two labels sum to the third. Comparing the smallest possible pair with the largest label gives 2n + 3 ≤ n + 7, so the base order lies between two and four.

For base orders two, three and four, the ordered pairs of disjoint balanced sign patterns number 24, zero and eight, respectively. At order four either pattern may use either of the two chosen base labels. For each pair of labels and compatible patterns, the kernel checks the orientation search with a budget of eight internal arcs. The search fixes one signed choice per unordered pair, removes the first remaining vertex once its weight equation holds, and updates each remaining target weight. Its completeness proof reads these signed choices from the graph. The degree sum counts each internal arc twice.

On the edgeless base labeled 1 and 2, the nine internal arcs in high-label coordinates are 3→9, 4→9, 5→6, 5→8, 6→7, 7→5, 8→3, 8→4 and 9→5. Their weights in increasing label order are (−1, −1, 2, −2, 1, −2, 2). The equal label sums at sites 1 and 2 are 7 and 14, respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites.twoSites_minimum`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments](DDMOGThreeNodeOrnaments.md)
