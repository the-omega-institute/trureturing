# Proper boxes and exact double covers

## Abstract

Proper boxes and exact double covers

**Definition 1.1 (Points).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.Point`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.Point` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A point in dimension d assigns one of three colors to each of the d coordinates.

**Definition 1.2 (Proper boxes).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.Box`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.Box` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A box consists of one nonempty proper subset of the three colors at each coordinate.

**Definition 1.3 (Two-element sides).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.k`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.k` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The number k of a box counts its two-element sides.

**Definition 1.4 (Points of a box).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.pts`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.pts` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The points of a box are the product of its coordinate sides.

**Definition 1.5 (Exact double cover).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.IsDoubleCover`

*Formalization.* `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.IsDoubleCover` (`✓ std3`).

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Each point is in the boxes at exactly two indices. Distinct indices may carry equal boxes.

**Theorem 1.6 (Side sizes).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.side_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.side_card` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Every side of a proper ternary box has cardinality one or two.

**Theorem 1.7 (Point membership).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.mem_pts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.mem_pts` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A point is in a box precisely when it belongs to every coordinate side.

**Theorem 1.8 (Product volume).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.card_pts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.card_pts` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The box cardinality is the product of the side cardinalities.

**Theorem 1.9 (Volume from side counts).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.card_pts_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.card_pts_eq` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

A box with k two-element sides has 2 to the power k points.

**Theorem 1.10 (Total incidence).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.volume`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.volume` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

Summing box volumes over an exact double cover gives twice the cardinality of the ternary cube.

**Theorem 1.11 (Side-count bound).**

Lean statement: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.k_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.k_le` (`✓ std3`). ∎

*Citation.* Patrick White (2026). *New bounds for double covers of the discrete box {0,1,2}^d*. DOI: [10.48550/arXiv.2607.09014](https://doi.org/10.48550/arXiv.2607.09014). URL: <https://arxiv.org/abs/2607.09014v1>.

*Commentary.*

The number of two-element sides is at most the dimension.

## References

- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.Box`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.IsDoubleCover`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.Point`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.card_pts`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.card_pts_eq`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.k`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.k_le`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.mem_pts`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.pts`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.side_card`
- Truth anchor: `D5/S3/Combinatorics/TernaryDoubleCover/BoxModel.volume`
