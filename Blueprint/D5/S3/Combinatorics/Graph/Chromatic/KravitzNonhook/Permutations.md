# Permutations contributing to a partition transfer

## Abstract

Permutations contributing to a partition transfer

**Definition 1.1 (Transfer between two rows).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.transfer`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.transfer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

For an integer tuple, add one at l and subtract one at r.

**Definition 1.2 (Required exponent vector).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.displaced`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.displaced` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

At row i the required coloring exponent is λᵢ plus σ(i) minus i.

**Theorem 1.3 (Adjacent swaps in the transfer interval).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.contributing_permutations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.contributing_permutations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Let λ be a weakly decreasing integer tuple on Fin n and let l < r. The transferred tuple adds one to row l and subtracts one from row r. Assume that the transferred tuple is weakly decreasing and that the original tuple is constant on the interval from l through r or that r = l + 1.

The displacement tuple of σ has entries λᵢ + σ(i) − i. Its entries agree with the transferred tuple up to permutation exactly when σ swaps consecutive rows i and i + 1 for some l ≤ i < r. Prefix sums force σ to preserve every prefix outside the transfer interval. Inside a constant block the squared-sum identity forces precisely two moved rows.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.contributing_permutations`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.displaced`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Permutations.transfer`
