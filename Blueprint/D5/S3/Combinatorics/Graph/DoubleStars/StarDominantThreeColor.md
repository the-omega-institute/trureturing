# Star-dominant double stars with three colors

## Abstract

Three-color counterexamples to the double-star formula in the star-dominant regime.

**Theorem 1.1 (An infinite family above the spanning order).**

$$\forall a \in \mathbb{N},\; 4 \le a \Rightarrow \left(\operatorname{IsLeast}\left(\{n \in \mathbb{N} \mid \operatorname{Forces}\left(3, \operatorname{StarGraph}\left(2a+2+1\right), n\right)\}, 3a+5\right) \land \left(a+(2a+2)+2 < 3a+5 \land \left(\exists chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(3a+5\right), \operatorname{Fin}\left(3\right)\right),\; \neg \operatorname{HasCopy}\left(\operatorname{DoubleStar}\left(a, 2a+2\right), chi\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples` (`✓ std3`). ∎

*Resolves.* `Problems/khamseh-safareh-2026-problem-9-2-three-color-star-dominant` (refuted) by `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khamseh-safareh-2026-problem-9-2-three-color-star-dominant","declaration_gid":"D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For the three-color clause of the last sentence of Problem 9.2, take b = 2a+2. Forces and HasCopy are the shared AffinePalette predicates. StarGraph(k) is Mathlib's starGraph centered at the Unit vertex of Unit ⊕ Fin k. DoubleStar(a,b) is AffinePalette.doubleStar, with adjacent centers and a and b pendant leaves. The exact forcing order for the star with b+1 leaves is 3a+5, by OneOmissionStar.star_threshold at m = a+1. The double star has one fewer vertex. Color the host using its residue classes modulo sixteen. Use the cubic cosets of the differences in the Greenwood–Gleason coloring between classes and color zero within a class. Distinct classes with an eligible center edge have two common neighbor classes of the omitted color. Centers in the same class have five common neighbor classes of that color. All classes are inhabited, so in both cases two distinct host vertices are joined to both centers in the omitted color. Neither vertex can be in the image of the double star. Since the host permits only one unused vertex, this contradicts the prediction of Question 1.2 for every a in the family. The map preserves the tree edges and permits additional host edges on its image. Colorings may use any subset of the palette. [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2) · [Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · [Greenwood–Gleason, Section 4, Theorem 4](https://doi.org/10.4153/CJM-1955-001-4)

**Theorem 1.2 (Common neighbors in the omitted color).**

$$\forall n \in \mathbb{N},\; \forall q \in \mathbb{N},\; 16q \le n \Rightarrow \left(\exists chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(3\right)\right),\; \forall c \in \operatorname{Fin}\left(3\right),\; \forall x \in \operatorname{Fin}\left(n\right),\; \forall y \in \operatorname{Fin}\left(n\right),\; \operatorname{Adj}\left(\operatorname{compl}\left(\operatorname{labelGraph}\left(chi, c\right)\right), x, y\right) \Rightarrow \left(\exists W \in \operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{card}\left(W\right) = 2q \land \left(\forall z \in \operatorname{Fin}\left(n\right),\; z \in W \Rightarrow \left(\operatorname{Adj}\left(\operatorname{labelGraph}\left(chi, c\right), x, z\right) \land \operatorname{Adj}\left(\operatorname{labelGraph}\left(chi, c\right), y, z\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.exists_coloring_common_neighbors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

If 16q ≤ n, the residue-class coloring has at least q vertices in every class. Every center pair adjacent in the complement of a color graph has two distinct common neighbor classes in that color. Taking q vertices from each class gives a set of exactly 2q common neighbors. The same coloring works for all eligible pairs and colors at a fixed host order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.exists_coloring_common_neighbors`
- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette](../BalancedDoubleStars/AffinePalette.md)
- Dependency: [D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar](OneOmissionStar.md)
