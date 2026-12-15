# One-omission Ramsey thresholds for stars

## Abstract

The three-color Ramsey threshold with one omitted color for an odd-leaf star.

**Theorem 1.1 (Exact threshold for an odd number of leaves).**

$$\forall m \in \mathbb{N},\; \operatorname{IsLeast}\left(\{n \in \mathbb{N} \mid \operatorname{Forces}\left(3, \operatorname{StarGraph}\left(2m+1\right), n\right)\}, 3m+2\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.star_threshold` (`✓ std3`). ∎

*Citation.* Amir Khamseh and Gholamreza Omidi (2012). *A generalization of Ramsey theory for stars and one matching*. DOI: [10.48550/arXiv.1203.2339](https://doi.org/10.48550/arXiv.1203.2339). URL: <https://arxiv.org/pdf/1203.2339v1#page=4>.

*Commentary.*

StarGraph(k) is Mathlib's starGraph centered at the Unit vertex of Unit ⊕ Fin k. Forces is AffinePalette.Forces. Every labeling of the complete host from the three-color palette must admit an injective star copy whose edges omit one common color. Colors may be unused and extra edges on the image are allowed.

Khamseh–Omidi, Theorem 2.5, gives this threshold with t = 3 and common leaf count k = 2m+1. For m ≥ 1 the two-color threshold is 2k, so k ≤ 2k−1 as required. The sum of the three k−1 terms is 6m, giving x = 3m+1. All three leaf counts are odd, so the theorem gives x+1. For m = 0 a single edge forces the one-leaf star, so the threshold is 2. Khamseh–Omidi cite Chung–Chung–Liu for the earlier case t = 3.

At order 3m+2 the three raw color degrees at a vertex sum to 3m+1. Some color has degree at most m, so its complement supplies at least 2m+1 neighbors. This is the degree argument of Khamseh–Safareh, Lemma 2.1. At order 3m+1, take three parts of size m and one extra vertex. Color edges within a part and from that part to the extra vertex by the part's index. Color edges between two parts by the third index. Every vertex then has degree m in each color, and each omitted-color graph has degree 2m. Restricting this labeling treats every smaller order. [Three-part proof](https://github.com/the-omega-institute/trureturing/issues/44384#issuecomment-7716018707) · [Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar.star_threshold`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette](../BalancedDoubleStars/AffinePalette.md)
