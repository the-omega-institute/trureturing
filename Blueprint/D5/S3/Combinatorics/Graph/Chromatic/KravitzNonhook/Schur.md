# Finite-variable Schur expansion and extraction

## Abstract

Finite-variable Schur expansion and extraction

**Definition 1.1 (Schur determinant quotient).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schur`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schur` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Divide the alternant at λ plus the staircase by the Vandermonde in the fraction ring.

**Definition 1.2 (Schur coefficient readout).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schurCoefficient`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schurCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

In the product of the Vandermonde and the input polynomial, take the monomial coefficient at the index plus the staircase.

**Theorem 1.3 (Coefficient in a Schur expansion).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schurCoefficient_eq_of_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schurCoefficient_eq_of_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

If an integer polynomial is presented in the fraction ring as a finite integral combination of determinant quotients at weakly decreasing tuples, then its alternant readout at a weakly decreasing tuple equals the scalar assigned to the tuple in that finite set, and is zero outside the set. Distinct strictly decreasing shifted exponents have disjoint permutation orbits.

**Theorem 1.4 (Schur expansion of the proper-coloring polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.chromatic_schur_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.chromatic_schur_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For any finite simple graph and any finite palette, its proper-coloring polynomial admits a finite expansion in Schur determinant quotients at weakly decreasing nonnegative tuples with integral coefficients given by the alternant readout. Color relabeling proves symmetry. Multiplication by the Vandermonde makes the polynomial alternating, whose signed exponent orbits give the expansion.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.chromatic_schur_expansion`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schur`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schurCoefficient`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur.schurCoefficient_eq_of_expansion`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant](Alternant.md)
