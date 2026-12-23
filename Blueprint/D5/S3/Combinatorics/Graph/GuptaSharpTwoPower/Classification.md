# Sharp cyclic labelings at powers of two

## Abstract

Sharp cyclic labelings at powers of two.

**Definition 1.1 (Adjacency in a fixed cyclic labeling).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.cyclicAdjacency`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.cyclicAdjacency` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Pull back a simple graph along the given bijective labeling and take the rational zero-one adjacency matrix.

**Definition 1.2 (Classification at every power of two).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.PowerOfTwoClassification`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.PowerOfTwoClassification` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The exponent is r plus one. At order two the matrix is the adjacency of the complete graph. At higher orders, the parity step sets exist and satisfy the scalar tests.

**Theorem 1.3 (Classification of sharp cyclic labelings).**

$$\forall V \in \mathrm{Type}\left(u\right),\; \forall r \in Nat,\; \forall G \in \mathrm{SimpleGraph}\left(V\right),\; \forall label \in \mathrm{Equiv}\left(\mathrm{ZMod}\left(2^{r + 1}\right), V\right),\; (\exists x \in V,\; \exists y \in V,\; \mathrm{Adj}\left(G, x, y\right)) \Rightarrow \left((\mathrm{Sharp}\left(\mathrm{comap}\left(G, label\right)\right) \Leftrightarrow \mathrm{PowerOfTwoClassification}\left(r, \mathrm{cyclicAdjacency}\left(G, label\right)\right)) \land (\mathrm{edgeEnergy}\left(\mathrm{comap}\left(G, label\right)\right) = (2^{r + 1})^{2} \cdot \mathrm{trace}\left((\mathrm{adjMatrix}\left(\mathrm{comap}\left(G, label\right), Nat\right))^{4}\right) \Leftrightarrow \mathrm{PowerOfTwoClassification}\left(r, \mathrm{cyclicAdjacency}\left(G, label\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result` (`✓ std3`). ∎

*Resolves.* `Problems/gupta-ferguson-2026-sharp-power-two-labelings` (proved) by `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gupta-ferguson-2026-sharp-power-two-labelings","declaration_gid":"D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

The result fixes the bijection from the cyclic labels to the vertices and assumes an edge. Both Definition 3.12 sharpness and the natural-number equality of Theorem 3.15 are equivalent to the same structural criterion. The order-two case is K₂.

Pull back G along the labeling. In GuptaSharpSpectralEquality, sharp_iff_spectralEquality identifies the literal Fourier-ratio definition with the directed-edge energy equality, and edgeEnergy_eq_trace_fourth_iff_columnSparse identifies that equality with column sparsity of F A F*. The two factors of the square root of the order multiply to the order in the literal transform. Thus F A F* is the mixed-sign fourierMatrix of the rational labeled adjacency, with the prefactor 1/N. The structural argument uses the parity decomposition and sparseColumns_iff_scalarTests.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.PowerOfTwoClassification`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.cyclicAdjacency`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result`
- Dependency: [D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality](../Fourier/GuptaSharpSpectralEquality.md)
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Scalar](Scalar.md)
