# Stability of the chromatic Schur coefficient

## Abstract

Stability of the chromatic Schur coefficient

**Definition 1.1 (Padded index).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability.padZeros`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability.padZeros` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Append the given number of zero entries to the original tuple.

**Theorem 1.2 (Zero-padding the Schur index).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability.schurCoefficient_chromatic_padZeros`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability.schurCoefficient_chromatic_padZeros` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For every finite simple graph, natural tuple λ and number of extra colors, the alternant readout at λ padded with one zero per extra color equals the readout for the original palette at λ. Setting the last variable to zero discards colorings that use that color. The specialized Vandermonde is the previous one multiplied by the product of the earlier variables, which cancels the staircase shift in the target exponent.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability.padZeros`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability.schurCoefficient_chromatic_padZeros`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Schur](Schur.md)
