# A spanning double star on 8 vertices

## Abstract

The balanced double star with three leaves per center in a three-colored complete graph.

**Definition 1.1 (Avoiding coloring).**

$$\exists chi \in \operatorname{Coloring}\left(3\right),\; \neg\operatorname{HasSpanningCopy}\left(chi\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The quantified labeling assigns one of three colors to each edge. A copy spans the host and its edges omit at least one color.

**Theorem 1.2 (Every coloring contains a copy).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

A normalized avoiding coloring would satisfy the edge, degree, common-neighbor and order clauses. The resolution certificate derives the empty clause from these same clauses. Hence every coloring admits a pair of centers and an omitted color for the spanning copy.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.result`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates](ColoringCertificates.md)
