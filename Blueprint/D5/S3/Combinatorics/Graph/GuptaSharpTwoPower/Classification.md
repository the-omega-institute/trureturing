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

**Definition 1.3 (Directed-edge pair counts).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.directedEdgePairCount`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.directedEdgePairCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

For a prescribed sum in the product of cyclic label groups, count first directed edges whose complementary summand is also a directed edge. The two orientations of each undirected edge are included.

**Definition 1.4 (Source directed-edge additive energy).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.labeledEdgeEnergy`

*Formalization.* `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.labeledEdgeEnergy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Sum the squares of the directed-edge pair counts over all prescribed sums.

**Theorem 1.5 (Classification of sharp cyclic labelings).**

Lean statement: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result` (`✓ std3`). ∎

*Resolves.* `Problems/gupta-ferguson-2026-sharp-power-two-labelings` (proved) by `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gupta-ferguson-2026-sharp-power-two-labelings","declaration_gid":"D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

For every simple graph with an edge and every fixed bijective cyclic labeling at a positive power of two, the literal directed-edge additive energy equals the square of the order times the fourth adjacency trace exactly when the classification holds. Theorem 3.15 of Gupta et al. identifies this equality with sharpness in Definition 3.12. The order-two graph is K₂. The branch for orders with several distinct prime divisors is separate.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.PowerOfTwoClassification`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.cyclicAdjacency`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.directedEdgePairCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.labeledEdgeEnergy`
- Truth anchor: `D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Classification.result`
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Energy](Energy.md)
- Dependency: [D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Scalar](Scalar.md)
