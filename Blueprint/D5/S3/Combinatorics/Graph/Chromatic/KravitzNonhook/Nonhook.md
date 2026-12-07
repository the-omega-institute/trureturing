# A multipartite witness for a nonhook tuple

## Abstract

A multipartite witness for a nonhook tuple

**Definition 1.1 (Transfer endpoints).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook.TransferInterval`

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook.TransferInterval` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

The first disjunct requires the part at r to be at least two, all rows before l to have strictly larger parts than row l, all rows after r to have strictly smaller parts than row r, and all rows from l through r to have the part at l. The second requires l and r to be the first two rows, with the first part strictly larger and no repeated part of size at least two.

**Theorem 1.2 (Connected transfer witness).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook.nonhook_negative_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook.nonhook_negative_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Commentary.*

Every positive weakly decreasing tuple λ on Fin (k + 2) with second part at least two admits l < r and positive weakly decreasing shores obtained by a transfer from r to l. The graph has as many vertices as the sum of the parts and is connected. The interval is a maximal constant block of parts at least two, or the endpoints are the first two rows with distinct parts and no part of size at least two is repeated.

When a repeated block of parts at least two exists, the construction takes a maximal such block. Otherwise it transfers one unit from the second part to the first. At the shore count the Vandermonde coefficient at λ plus the staircase equals minus (r − l) times the product of the factorials of the shore-size multiplicities and is strictly negative.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook.TransferInterval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook.nonhook_negative_coefficient`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant](Alternant.md)
