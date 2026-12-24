# Rank-four adjacency forces zero three-minors

## Abstract

Rank-four adjacency forces zero three-minors

**Definition 1.1 (The four adjacency templates).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.Shape`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.Shape` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

The templates are a single edge, two disjoint edges, a path on four vertices and a path on five vertices, with a separate class for isolated vertices.

**Theorem 1.2 (Binary rank-two templates).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.classify`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.classify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

A nonzero Boolean-valued bipartite matrix with all three-by-three minors zero admits one of the four templates. Each active class is occupied, each side only uses labels on its designated side or the isolated class, and the cross entries are exactly those of the template. A nonzero two-by-two minor gives the two pivot patterns. Completing the rows and columns using the vanishing three-minors yields the listed forms.

**Theorem 1.3 (Rank-four adjacency forces zero three-minors).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.zeroThreeMinors_of_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.zeroThreeMinors_of_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

If a finite simple graph admits a proper Boolean coloring and its real adjacency rank is at most four, every three-by-three minor of its Boolean biadjacency matrix vanishes. Otherwise the corresponding real six-by-six permuted adjacency submatrix has the three-by-three block and its transpose on the diagonal and has rank six.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.Shape`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.classify`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo.zeroThreeMinors_of_rank`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral](Spectral.md)
