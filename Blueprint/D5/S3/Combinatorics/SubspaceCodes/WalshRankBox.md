# Exact ordered rank-width repair by a tagged median

## Abstract

Exact ordered rank-width repair by a tagged median

**Theorem 1.1 (A verified median split computes and attains the ordered box optimum).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.ordered_rank_box_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.ordered_rank_box_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pool the top lower endpoints and the bottom upper endpoints with distinct tags, preserving equal-weight multiplicities. The upper-half sum minus the bottom upper-endpoint sum is the exact attainable width. The clamped vector attains that width, and every ordered competitor with a separating cutoff has at least that width. The external finite-sorting construction of the median split is documented separately.

**Theorem 1.2 (An inverted coordinate pair can be swapped while keeping both box constraints).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.swap_crossed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.swap_crossed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When both box endpoints are in the same order, swapping crossed coordinate values preserves membership. This local exchange is the ingredient used in the written sorting reduction.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.ordered_rank_box_optimum`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.swap_crossed`
