# Affine palette counterexamples for double stars

## Abstract

Two affine slopes per color give counterexamples to the double-star formula for every palette of at least four colors.

**Definition 1.1 (Ordinary color-omitting copy).**

$$\forall U \in \operatorname{Type},\; \forall V \in \operatorname{Type},\; \forall t \in \mathbb{N},\; \forall G \in \operatorname{SimpleGraph}\left(U\right),\; \forall chi \in \operatorname{TopEdgeLabeling}\left(V, \operatorname{Fin}\left(t\right)\right),\; \operatorname{HasCopy}\left(G, chi\right) \iff \exists c \in \operatorname{Fin}\left(t\right),\; \exists f \in \operatorname{Embedding}\left(U, V\right),\; \operatorname{map}\left(G, f\right) \le \operatorname{complement}\left(\operatorname{colorGraph}\left(chi, c\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.HasCopy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For a graph G on U and an edge labeling chi of the complete graph on V, an ordinary copy is a vertex injection that takes every edge of G into the complement of the graph of one common omitted color. Extra host edges are allowed.

**Definition 1.2 (Common neighbors in the omitted color).**

$$\forall t \in \mathbb{N},\; \forall N \in \mathbb{N},\; \forall chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(N\right), \operatorname{Fin}\left(t\right)\right),\; \operatorname{commonNeighborCheck}\left(chi\right) = \operatorname{true} \iff \forall c \in \operatorname{Fin}\left(t\right),\; \forall x \in \operatorname{Fin}\left(N\right),\; \forall y \in \operatorname{Fin}\left(N\right),\; \operatorname{Adj}\left(\operatorname{complement}\left(\operatorname{colorGraph}\left(chi, c\right)\right), x, y\right) \Rightarrow \left(\exists w \in \operatorname{Fin}\left(N\right),\; \operatorname{Adj}\left(\operatorname{colorGraph}\left(chi, c\right), x, w\right) \land \operatorname{Adj}\left(\operatorname{colorGraph}\left(chi, c\right), y, w\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.commonNeighborCheck` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

For each color c and each pair joined by an edge avoiding c, the check requires a vertex joined to both endpoints in color c.

**Theorem 1.3 (The affine coloring).**

$$\forall p \in \mathbb{N},\; \forall t \in \mathbb{N},\; \operatorname{Prime}\left(p\right) \Rightarrow \left(1 \le t \Rightarrow \left(2t \le p \Rightarrow \left(\exists chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(p^{2}\right), \operatorname{Fin}\left(t\right)\right),\; \operatorname{commonNeighborCheck}\left(chi\right) = \operatorname{true}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.exists_affine_labeling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Use the points of the affine plane over the field of p elements. Assign slopes 2c and 2c+1 to color c and assign the remaining slopes and the vertical direction to color zero. The assigned slopes are distinct residues. For an edge avoiding c, intersect the line of slope 2c through its first endpoint with the line of slope 2c+1 through its second endpoint. The two distinct slopes give a unique intersection. Equality with either endpoint would give color c to the original edge, so this intersection supplies the required common neighbor.

**Definition 1.4 (Comparison at the spanning order).**

$$\forall t \in \mathbb{N},\; \forall p \in \mathbb{N},\; \operatorname{Counterexample}\left(t, p\right) \iff (\operatorname{let} a := \left\lfloor\frac{\operatorname{max}\left(p^{2}-3, 0\right)}{2}\right\rfloor\quad\operatorname{let} b := a+1\quad\operatorname{in} 1 \le a \land \left(a \le b \land \left(a+b+2 = p^{2} \land \left(\left(\exists chi \in \operatorname{TopEdgeLabeling}\left(\operatorname{Fin}\left(p^{2}\right), \operatorname{Fin}\left(t\right)\right),\; \neg \operatorname{HasCopy}\left(\operatorname{D}\left(a, b\right), chi\right)\right) \land \left(\operatorname{Forces}\left(t, \operatorname{Star}\left(b+1\right), p^{2}\right) \land \left(\exists r \in \mathbb{N},\; \left(\operatorname{Forces}\left(t, \operatorname{Star}\left(b+1\right), r\right) \land \left(\forall m \in \mathbb{N},\; \operatorname{Forces}\left(t, \operatorname{Star}\left(b+1\right), m\right) \Rightarrow r \le m\right)\right) \land \left(\forall n \in \mathbb{N},\; \operatorname{Forces}\left(t, \operatorname{D}\left(a, b\right), n\right) \Rightarrow \operatorname{max}\left(r, a+b+2\right) < n\right)\right)\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.Counterexample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

Here a is the floor of (p squared minus 3) divided by 2, using natural subtraction, and b is a+1. The graph D(a,b) has adjacent centers with a leaves at the first and b at the second. Forces(t,G,n) means every t-coloring of the complete graph on n vertices has an ordinary copy of G omitting a color. Every embedding of D(a,b) at the stated order is surjective. The common neighbor in the omitted color can be neither center nor a leaf, contradicting surjectivity. This is the obstruction in condition (C4) of the published embedding criterion at zero slack. At any vertex, the least color degree is at most a by averaging, leaving at least b+1 neighbors available for the star. Restriction preserves avoidance on smaller complete hosts. [Lemma 2.2(C4)](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2) · [Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1)

**Theorem 1.5 (Counterexamples for every palette of at least four colors).**

$$\forall t \in \mathbb{N},\; 4 \le t \Rightarrow \left(\left(\forall p \in \mathbb{N},\; \operatorname{Prime}\left(p\right) \Rightarrow \left(\operatorname{Odd}\left(p\right) \Rightarrow \left(2t \le p \Rightarrow \operatorname{Counterexample}\left(t, p\right)\right)\right)\right) \land \left(\forall M \in \mathbb{N},\; \exists p \in \mathbb{N},\; M \le p \land \left(\operatorname{Prime}\left(p\right) \land \left(\operatorname{Odd}\left(p\right) \land \left(2t \le p \land \operatorname{Counterexample}\left(t, p\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.result` (`✓ std3`). ∎

*Resolves.* `Problems/khamseh-safareh-2026-problem-9-2-affine-palette` (refuted) by `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khamseh-safareh-2026-problem-9-2-affine-palette","declaration_gid":"D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amir Khamseh and Mohammad Hassan Safareh (2026). *On (t-1)-chromatic Ramsey number of double stars*. DOI: [10.48550/arXiv.2612.18292](https://doi.org/10.48550/arXiv.2612.18292). URL: <https://arxiv.org/html/2612.18292v1#S9.Thmtheorem1>.

*Commentary.*

The least forcing order for the star exists and is at most p squared. The double star has p squared vertices and every forcing order for it is strictly greater than p squared. Thus the proposed equality in Question 1.2 fails for each t at least four, answering that clause of Problem 9.2. The unboundedness of the primes gives unbounded eligible p and hence infinitely many distinct leaf pairs for each such t. [Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · [Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.Counterexample`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.HasCopy`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.commonNeighborCheck`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.exists_affine_labeling`
- Truth anchor: `D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.result`
