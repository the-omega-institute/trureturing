# Three-color counterexamples above the double-star order

## Abstract

At the exact three-color star threshold, a Greenwood–Gleason blow-up avoids the double star.

**Definition 1.1 (The proposed three-color formula).**

$$\operatorname{claim} \iff \forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall r \in \mathbb{N},\; 1 \le a \Rightarrow \left(a \le b \Rightarrow \left(\left(\operatorname{Forces}\left(3, \operatorname{star}\left(b+1\right), r\right) \land \left(\forall n \in \mathbb{N},\; \operatorname{Forces}\left(3, \operatorname{star}\left(b+1\right), n\right) \Rightarrow r \le n\right)\right) \Rightarrow \left(a+b+2 \le r \Rightarrow \left(\operatorname{Forces}\left(3, \operatorname{doubleStar}\left(a, b\right), \operatorname{max}\left(r, a+b+2\right)\right) \land \left(\forall n \in \mathbb{N},\; \operatorname{Forces}\left(3, \operatorname{doubleStar}\left(a, b\right), n\right) \Rightarrow \operatorname{max}\left(r, a+b+2\right) \le n\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Forces(3,G,n) means every three-coloring of the complete graph on n vertices contains a vertex injection of G whose edges omit one common color. Extra edges among the image vertices are allowed. The universal assertion restricts Question 1.2 to positive ordered leaf counts and to the three-color case specified in the final sentence of Problem 9.2, where the least star forcing order is at least the order of the double star. [Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

**Theorem 1.2 (Failure at one spare vertex).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.result` (`✓ std3`). ∎

*Resolves.* `Problems/khamseh-safareh-2026-problem-9-2-three-color` (refuted) by `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khamseh-safareh-2026-problem-9-2-three-color","declaration_gid":"D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For every a at least four, take b = 2a + 2. On 3a + 4 vertices, split the host into three parts of size a + 1 and one extra vertex. Use the part color within each part and on its edges to the extra vertex. Between different parts use the third color. Every vertex has a + 1 incident edges of each color, so omitting any color leaves degree b. Restriction gives avoidance at smaller orders. At 3a + 5 vertices or more, averaging the incident color degrees gives b + 1 neighbors avoiding some color, so the least star forcing order is 3a + 5. At this order, reduce the host vertex labels modulo 16 and inherit the Greenwood–Gleason color between distinct residue classes. Use color zero within a class. The finite certificate gives two distinct common neighbors in the omitted color for every eligible pair of centers, including when they project to the same base vertex. Neither neighbor can appear in the double-star copy, which would leave only one vertex unused. Restricting the coloring rules out forcing at every smaller order as well. The uniform comparison applied at a = 4 contradicts the universal assertion. [Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1) · [Lemma 2.2(C4)](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeColorStarThreshold.result`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette](AffinePalette.md)
