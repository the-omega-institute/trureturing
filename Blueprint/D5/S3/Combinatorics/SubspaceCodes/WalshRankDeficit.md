# Exact localization of the weighted Walsh rank deficit

## Abstract

Exact localization of the weighted Walsh rank deficit

**Theorem 1.1 (Only the active rank and its two adjacent ranks contribute).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.exact_rank_localization`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.exact_rank_localization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the unchanged literal unequal-weight Walsh response with deletion, once the active support is a complete rank, every distant parity site has zero contribution. The deficit is the exact sum of the upward and downward plateau excursions on the active rank and the two adjacent-rank losses.

**Theorem 1.2 (Incidence counting bounds the two losses separately).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.directional_rank_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.directional_rank_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A lower neighbor is charged only to upward excursions and an upper neighbor only to downward excursions. The actual Boolean valences yield an asymmetric two-sided bound, including ranks zero and the full rank. The theorem assumes a complete active rank and does not classify near-optimal quantum routing.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.directional_rank_deficit`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WalshRankDeficit.exact_rank_localization`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity](WeightedCircuitParity.md)
