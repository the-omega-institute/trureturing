# Alternant coefficient of a partition transfer

## Abstract

Alternant coefficient of a partition transfer

**Definition 1.1 (Alternant determinant).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.alternant`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.alternant` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For an exponent tuple a, take the determinant of the matrix whose entry in row i and column j is xⱼ to the power aᵢ.

**Definition 1.2 (Staircase exponents).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.delta`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.delta` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

At zero-based index i in Fin n, the staircase exponent is n − 1 − i.

**Definition 1.3 (Vandermonde determinant).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.vandermonde`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.vandermonde` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Take the alternant at the staircase tuple.

**Theorem 1.4 (Determinant expansion of an alternant).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.alternant_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.alternant_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For a tuple a on Fin n, the determinant of the matrix with entries xⱼ raised to aᵢ expands as the sum over permutations σ of sign(σ) times the monomial whose exponents are a composed with σ.

**Theorem 1.5 (Exact signed coefficient at the shore count).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.coeff_vandermonde_chromatic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.coeff_vandermonde_chromatic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

With l < r, start with a weakly decreasing natural tuple λ. The positive, weakly decreasing shore-size vector is its transfer from r to l. Assume that λ is constant on the closed transfer interval or that the endpoints are adjacent.

The coefficient at λ plus the staircase in the product of the Vandermonde and the multipartite chromatic polynomial in n variables is minus (r − l) times the product of the factorials of the shore-size multiplicities. Every contributing permutation is an adjacent swap, and its coloring factor equals the same positive multiplicity.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.alternant`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.alternant_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.coeff_vandermonde_chromatic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.delta`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant.vandermonde`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic](Chromatic.md)
