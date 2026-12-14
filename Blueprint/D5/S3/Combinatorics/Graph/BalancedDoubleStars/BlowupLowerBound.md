# A blow-up lower bound for balanced double stars

## Abstract

A three-color blow-up excludes balanced double stars that omit a color.

**Definition 1.1 (Ordinary copy).**

$$\forall a \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(3\right)\right),\; \operatorname{HasCopy}\left(a, chi\right)\iff\exists c \in \operatorname{Fin}\left(3\right),\; \exists f \in \operatorname{Embedding}\left(\operatorname{V}\left(a\right), \operatorname{Fin}\left(n\right)\right),\; \operatorname{map}\left(\operatorname{D}\left(a, a\right), f\right)\le\operatorname{complement}\left(\operatorname{G}\left(chi, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.HasCopy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The vertex set V(a) has two adjacent centers and two disjoint sets of a leaves. The graph G(chi,c) consists of the host edges of color c. The injective vertex map need only preserve the edges of the double star into the complement of G(chi,c). Additional host edges among the chosen vertices are allowed.

**Theorem 1.2 (Blow-up obstruction).**

$$\forall a \in \mathbb{N},\; 6 \le a \Rightarrow \left(\exists chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(2a+1+\left\lfloor\frac{2a+1}{13}\right\rfloor\right), \operatorname{Fin}\left(3\right)\right),\; \neg\operatorname{HasCopy}\left(a, chi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_blowup_avoiding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Put t equal to the natural quotient of 2a+1 by 13 and take N = 2a+1+t. Reduce each vertex modulo 14. Color distinct classes by the coloring in exists_six_witness and use color zero within each class. Each class w contains the t distinct indices 14i+w for i from 0 through t−1, since 14t ≤ N. If the centers lie in distinct classes and omit c on their edge, allPairsTwoSteps gives a common c-neighbor class. For equal classes, apply the same certificate against any different base vertex to obtain a c-neighbor. Every index in that class is joined to both centers in color c and is excluded from the copy. A copy together with these t indices would use 2a+2+t vertices, one more than the host has. For a ≥ 13 the host exceeds 2a+2 vertices. This answers the linear lower-bound question in Problem 9.2. The Ramsey number is at least 2a+2+t, which is greater than (2+2/13)a. The existence and value of the limit remain open here.

**Theorem 1.3 (Strict spanning excess).**

$$\forall a \in \mathbb{N},\; 6 \le a \Rightarrow \left(\exists chi \in \operatorname{Coloring}\left(a\right),\; \neg\operatorname{HasSpanningCopy}\left(chi\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_no_spanning_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For a ≥ 6, the quotient t is at least one. Restrict the host coloring to the first 2a+2 vertices. A spanning copy in the restriction would give an ordinary copy in the original host by composing with the inclusion. This rules out equality above five in the balanced cases of Problem 9.1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.HasCopy`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_blowup_avoiding`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound.exists_no_spanning_copy`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness](SixLeafWitness.md)
