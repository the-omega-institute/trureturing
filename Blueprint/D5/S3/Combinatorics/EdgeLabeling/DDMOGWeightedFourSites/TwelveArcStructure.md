# The twelve-arc case of the original four-site weighted join

## Abstract

A four-site ornament at the twelve-arc bound has twelve active vertices. Its successor permutation has one of three cycle types.

**Theorem 1.1 (Degree saturation, signed site triples, and the remaining cycle types).**

$$\operatorname{IsDDMLabeling}\left(G, g\right) \land \operatorname{UnshiftedAttachment}\left(4, G, g, H, h\right) \land \operatorname{edgeCount}\left(H\right) \le 12 \implies \operatorname{edgeCount}\left(H\right) = 12 \land \exists C : \operatorname{TwelveArcStructure}\left(|V|, H, h\right), \operatorname{cycleType}\left(C\right) \in \{\{12\}, \{3, 9\}, \{5, 7\}\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure.twelve_arc_structure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Let G and H be digraphs on arbitrary finite vertex types V and W, with integer labels g and h. Here C is the saturated structure on the original active subtype defined in Lean, and its cycle type is a multiset of lengths.

In Question 1.11 of arXiv:2611.10196v1, the original unshifted attachment balances the label sums of the two signs at each occupied site. Each site needs at least three nonzero-weight vertices, each with a positive indegree and outdegree. Both degree sums equal the arc count. At the twelve-arc bound there are exactly three active vertices per site, each with one incoming and one outgoing arc. All other vertices are isolated.

At each site the two majority labels sum to the minority label. Each original label exceeds the base order, so the minority label exceeds either majority label by more than the base order. This argument uses the original labels even when their restriction to the active vertices has gaps.

A step by two along the successor changes the label by the negative of the intervening weight. Its magnitude is at most the base order. In a directed square the two vertices reached by such a step have opposite weights, which violates the site separation.

If every step-by-two orbit has three vertices, each orbit has label diameter at most the base order and its weights sum to zero. The four minority weights also sum to zero, so three of them cannot occupy an entire orbit. Pick a majority vertex in the orbit with largest minimum label. Its minority partner would need a label larger than that minimum plus the base order, contradicting the diameter bound in the partner's orbit.

The remaining cycle partitions are (12), (3, 9), and (5, 7). Their feasibility and the proposed universal lower bound of thirteen internal arcs remain open in Lean.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcStructure.twelve_arc_structure`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/Scaled](../DDMOGWeightedThreeSites/Scaled.md)
