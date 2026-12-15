# Star-dominant double stars with three colors

## Abstract

Three-color counterexamples to the double-star formula in the star-dominant regime.

**Definition 1.1 (The target double star).**

$$\forall a \in \mathbb{N},\; \operatorname{D}\left(a\right) = \operatorname{comap}\left(\operatorname{leafInclusion}\left(a\right), \operatorname{balancedDoubleStar}\left(2a+2\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.starDominantDoubleStar` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The target has two centers and disjoint sets of a and 2a+2 leaves. Its vertex set V(a) is the disjoint sum of Bool and the two leaf sets. In the balanced double star with 2a+2 leaves at each center, keep the first a leaves on the false side and all leaves on the true side. The restricted graph keeps the center edge and precisely the corresponding pendant edges.

**Theorem 1.2 (An infinite family above the spanning order).**

$$\forall a \in \mathbb{N},\; 4 \le a \Rightarrow \left(\operatorname{IsLeast}\left(\{n \in \mathbb{N} \mid \operatorname{StarForces}\left(2a+2+1, n\right)\}, 3a+5\right) \land \left(a+(2a+2)+2 < 3a+5 \land \left(\exists chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(3a+5\right), \operatorname{Fin}\left(3\right)\right),\; \forall c \in \operatorname{Fin}\left(3\right),\; \forall f \in \operatorname{Embedding}\left(\operatorname{V}\left(a\right), \operatorname{Fin}\left(3a+5\right)\right),\; \neg (\operatorname{map}\left(\operatorname{D}\left(a\right), f\right) \le \operatorname{complement}\left(\operatorname{G}\left(chi, c\right)\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples` (`✓ std3`). ∎

*Resolves.* `Problems/khamseh-safareh-2026-problem-9-2-three-color-star-dominant` (refuted) by `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khamseh-safareh-2026-problem-9-2-three-color-star-dominant","declaration_gid":"D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For the three-color clause of the last sentence of Problem 9.2, take b = 2a+2. The exact forcing order for the star with b+1 leaves is 3a+5. The double star has one fewer vertex. Color the host using its residue classes modulo sixteen. Use the cubic cosets of the differences in the Greenwood–Gleason coloring between classes and color zero within a class. Distinct classes with an eligible center edge have two common neighbor classes of the omitted color. Centers in the same class have five common neighbor classes of that color. All classes are inhabited, so in both cases two distinct host vertices are joined to both centers in the omitted color. Neither vertex can be in the image of the double star. Since the host permits only one unused vertex, this contradicts the prediction of Question 1.2 for every a in the family. The map preserves the tree edges and permits additional host edges on its image. Colorings may use any subset of the palette.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.starDominantDoubleStar`
- Truth anchor: `D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor.star_dominant_counterexamples`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness](../BalancedDoubleStars/SixLeafWitness.md)
- Dependency: [D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar](OneOmissionStar.md)
