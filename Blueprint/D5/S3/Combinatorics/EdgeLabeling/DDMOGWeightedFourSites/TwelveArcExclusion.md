# Thirteen internal arcs for four occupied sites

## Abstract

A four-site ornament in the original unshifted join has at least thirteen internal arcs.

**Theorem 1.1 (The four-site lower bound).**

$$\operatorname{IsDDMLabeling}\left(G, g\right) \land \operatorname{UnshiftedAttachment}\left(4, G, g, H, h\right) \implies 13 \le \operatorname{edgeCount}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

The base and ornament are digraphs on arbitrary finite vertex types. The base has a consecutive DDM labeling. The attachment uses four occupied magnitudes and retains the original integer labels of the active vertices, including any gaps.

At twelve arcs the active successor has cycle lengths (12), (3, 9), or (5, 7). Taking two steps along the successor always gives two orbits. Each step changes the label by the negative weight of the intervening vertex. The weights read on each orbit sum to zero.

The four magnitudes are strictly increasing. Telescoping and the two-to-one multiplicity at each magnitude give two possible majority sign patterns up to reversing the cycles. The first magnitude and the two successive gaps determine the largest magnitude in each pattern.

The orbit equations express label differences as linear forms in these three positive integers. The checker generates the signed words from their multiplicities, fixes the starting positions using cycle rotations, and discards a word if two prefixes force a repeated label. The possible gaps satisfy the homogeneous orbit closure equation. Nonnegative combinations of the rays of this cone justify each linear inequality test.

At each site the two majority labels sum to the minority label. The resulting strict separations give contradictions within an orbit and between pairs directed oppositely across the two orbits. The checker also uses the exact balance and the label cutoff when the minority and one majority vertex share an orbit. These tests exclude every remaining signed word.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le`
