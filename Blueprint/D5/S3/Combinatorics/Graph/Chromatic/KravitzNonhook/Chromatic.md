# Proper colorings at the shore count

## Abstract

Proper colorings at the shore count

**Definition 1.1 (Finite-support exponent).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.exponent`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.exponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

The finitely supported exponent has coordinate f(i) at index i.

**Definition 1.2 (Color multiplicities).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.coloringExponent`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.coloringExponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

In a proper coloring, the exponent for a color is the number of vertices with that color.

**Definition 1.3 (Proper-coloring polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.chromatic`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.chromatic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For any finite simple graph and palette of n colors, sum one monomial per proper coloring with exponents given by its color multiplicities.

**Definition 1.4 (Shore multiplicity factor).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.multiplicityFactor`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.multiplicityFactor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Over the distinct shore sizes d, multiply the factorial of the number of shores of size d.

**Theorem 1.5 (Coordinate of an exponent).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.exponent_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.exponent_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

At any index i, the coordinate of the exponent associated to f is f(i).

**Theorem 1.6 (Chromatic polynomial at the shore count).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.chromatic_multipartite`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.chromatic_multipartite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Take a positive shore-size vector on Fin n and join vertices in distinct shores. In n colors, each proper coloring assigns a distinct color to each shore and is constant on the shore. The chromatic polynomial is the sum over permutations of the shore sizes of the corresponding monomials, counting each permutation once.

**Theorem 1.7 (Multiplicity of a shore exponent vector).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.matching_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.matching_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For any permutation of the shore-size vector, the number of permutations with the same exponent vector is the product of m_d factorials, where m_d is the number of shores of size d. The count follows by identifying each fiber with the permutations preserving the shore sizes.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.chromatic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.chromatic_multipartite`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.coloringExponent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.exponent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.exponent_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.matching_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic.multiplicityFactor`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations](Permutations.md)
