# One-omission Ramsey thresholds for stars

## Abstract

The three-color Ramsey threshold with one omitted color for an odd-leaf star.

**Definition 1.1 (Star forcing).**

$$\forall k \in \mathbb{N},\; \forall n \in \mathbb{N},\; \operatorname{StarForces}\left(k, n\right) \Leftrightarrow \left(\forall chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(3\right)\right),\; \exists c \in \operatorname{Fin}\left(3\right),\; \exists f \in \operatorname{Embedding}\left(\operatorname{V}\left(k\right), \operatorname{Fin}\left(n\right)\right),\; \operatorname{map}\left(\operatorname{star}\left(k\right), f\right) \le \operatorname{complement}\left(\operatorname{G}\left(chi, c\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.StarForces` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The target is K with one center and k leaves. Its vertex set V(k) is the disjoint sum of the center and Fin(k). The graph G(chi,c) consists of edges with label c. Every labeling into the three-color palette must admit an injective map that keeps all star edges in the complement of one color graph. A labeling may leave colors unused. Extra edges on the image are allowed.

**Theorem 1.2 (Exact threshold for an odd number of leaves).**

$$\forall m \in \mathbb{N},\; \operatorname{IsLeast}\left(\{n \in \mathbb{N} \mid \operatorname{StarForces}\left(2m+1, n\right)\}, 3m+2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.star_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

At order 3m+2 the three raw color degrees at a vertex sum to 3m+1. Some color has degree at most m, so its complement supplies at least 2m+1 neighbors. This is the degree argument of Lemma 2.1. At order 3m+1, take three parts of size m and one extra vertex. Color edges within a part and from that part to the extra vertex by the part's index. Color edges between two parts by the third index. Every vertex then has degree m in each color, and each omitted-color graph has degree 2m. Restricting this labeling treats every smaller order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.StarForces`
- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.star_threshold`
