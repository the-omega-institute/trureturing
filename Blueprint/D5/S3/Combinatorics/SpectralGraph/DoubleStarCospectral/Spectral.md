# Bipartiteness of cospectral graphs

## Abstract

Bipartiteness of cospectral graphs

**Definition 1.1 (A double star on finite labels).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.doubleStar`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.doubleStar` (`✓ std3`).

*Citation.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

The vertices zero and one are adjacent centres. The next a vertices are leaves of centre zero and the remaining b vertices are leaves of centre one.

**Definition 1.2 (Equal adjacency spectra).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.AreCospectral`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.AreCospectral` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Two finite simple graphs on the same finite vertex set have identical characteristic polynomials of their integer adjacency matrices.

**Theorem 1.3 (Adjacency rank from the spectrum).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.rank_eq_of_cospectral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.rank_eq_of_cospectral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Cospectral finite simple graphs have equal real adjacency rank. Their real symmetric adjacency matrices are Hermitian and their multisets of eigenvalues agree.

**Theorem 1.4 (Closed-walk traces from the spectrum).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.trace_pow_eq_of_cospectral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.trace_pow_eq_of_cospectral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

For each natural power the traces of the real adjacency matrices of cospectral finite simple graphs agree. Diagonalize both matrices using their Hermitian spectral theorems.

**Theorem 1.5 (Bipartiteness of cospectral graphs).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.cospectral_star_coloring`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.cospectral_star_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Every graph on forty vertices cospectral with the double star whose centres have four and thirty-four leaves admits a proper Boolean vertex coloring. Odd closed-walk traces vanish in the double star, and a finite graph without odd closed walks is two-colorable.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.AreCospectral`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.cospectral_star_coloring`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.doubleStar`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.rank_eq_of_cospectral`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Spectral.trace_pow_eq_of_cospectral`
