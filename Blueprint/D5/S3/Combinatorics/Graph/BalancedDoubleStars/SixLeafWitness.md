# A spanning double-star obstruction on fourteen vertices

## Abstract

The balanced double star with six leaves at each center in a three-colored complete graph.

**Definition 1.1 (Spanning copy).**

$$\forall a \in \mathbb{N},\; \forall chi \in \operatorname{Coloring}\left(a\right),\; \operatorname{HasSpanningCopy}\left(chi\right)\iff\exists c \in \operatorname{Fin}\left(3\right),\; \exists f \in \operatorname{Equiv}\left(\operatorname{V}\left(a\right), \operatorname{Fin}\left(2a+2\right)\right),\; \operatorname{map}\left(\operatorname{D}\left(a, a\right), f\right)\le\operatorname{complement}\left(\operatorname{G}\left(chi, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.HasSpanningCopy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The source vertex set V(a) consists of two centers and two disjoint sets of a leaves. The edge map must land in the complement of the graph of the omitted color. The bijection makes the copy spanning and additional host edges impose no condition.

**Definition 1.2 (Finite test).**

$$\forall a \in \mathbb{N},\; \forall chi \in \operatorname{Coloring}\left(a\right),\; \operatorname{hasSpanningCopyCheck}\left(chi\right)=\operatorname{decide}\left(\exists c \in \operatorname{Fin}\left(3\right),\; \exists x \in \operatorname{Fin}\left(2a+2\right),\; \exists y \in \operatorname{Fin}\left(2a+2\right),\; \operatorname{CriterionAt}\left(chi, c, x, y\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.hasSpanningCopyCheck` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The centers are distinct, their edge omits c, their degrees in color c are at most a, and their neighbor sets in color c are disjoint.

**Theorem 1.3 (The balanced zero-slack criterion).**

$$\forall a \in \mathbb{N},\; \forall chi \in \operatorname{Coloring}\left(a\right),\; \operatorname{HasSpanningCopy}\left(chi\right)\iff\operatorname{hasSpanningCopyCheck}\left(chi\right)=\operatorname{true}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.hasSpanningCopy_iff_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

In the reverse direction, choose a leaves at the first center by extending the second center's omitted-color neighbor set within the vertices available to the first center. The remaining a vertices are leaves at the second center. This proves the zero-slack balanced case of Lemma 2.2 and also allows zero leaves.

**Definition 1.4 (Six-leaf witness condition).**

$$\forall chi \in \operatorname{Coloring}\left(6\right),\; \operatorname{SixWitness}\left(chi\right)\iff(\forall c \in \operatorname{Fin}\left(3\right),\; \forall x \in \operatorname{Fin}\left(14\right),\; \forall y \in \operatorname{Fin}\left(14\right),\; \operatorname{edist}\left(\operatorname{G}\left(chi, c\right), x, y\right)\le2)\land\neg\operatorname{HasSpanningCopy}\left(chi\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.SixWitness` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Here G(chi,c) is the graph of color c. The extended distance takes the value infinity on disconnected pairs, so the bound includes connectivity.

**Theorem 1.5 (A three-color witness).**

$$\exists chi \in \operatorname{Coloring}\left(6\right),\; \operatorname{allPairsTwoSteps}\left(chi\right)=\operatorname{true}\land\operatorname{SixWitness}\left(chi\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.exists_six_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The explicit color table gives every distinct pair an edge or a common neighbor in each color. An omitted-color edge between the centers is forbidden, and a common neighbor cannot be a leaf at either center.

**Definition 1.6 (Universal property at order fourteen).**

$$\forall chi \in \operatorname{Coloring}\left(6\right),\; \operatorname{HasSpanningCopy}\left(chi\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The universal coloring property asks whether every three-coloring at this order contains a spanning copy with at most two colors.

**Theorem 1.7 (Failure of the universal property).**

$$\neg\operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The witness shows that the three-color Ramsey number with one omitted color in Problem 9.1 exceeds fourteen.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.HasSpanningCopy`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.SixWitness`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.exists_six_witness`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.hasSpanningCopyCheck`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.hasSpanningCopy_iff_criterion`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.result`
