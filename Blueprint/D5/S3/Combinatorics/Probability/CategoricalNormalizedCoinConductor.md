# General normalized coin conductor and exact categorical simplex grids

## Abstract

CategoricalNormalizedCoinConductor

The quantitative numerical semigroup step is now proved. Mathlib's existing cofinite gcd-one semigroup theorem supplies initial residue reachability, not the quantitative bound. A repeated prefix residue permits deletion of an exact intervening word. Minimal-length residue paths therefore have at most one visit per residue, and the weight bound gives the universal normalized conductor. The result includes positive largest weight one and two, and supplies the integer coin hypothesis of the previous native simplex theorem. In the resulting large-determinant categorical theorem, no coin threshold remains assumed; selection of a valid primitive-facet/vertex chart and its determinant denominator and normalized height certificates are still geometric steps. Small determinant cases and full sharpness assembly are separate.

**Theorem 1.1 (Initial residue path from existing cofiniteness theorem).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.residue_path_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.residue_path_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing gcd-one numerical semigroup existence theorem allows a path in every residue class.

**Theorem 1.2 (Exact deletion of a repeated residue interval).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.shorten_residue_path`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.shorten_residue_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal prefix residues permit removal of the intervening list segment, shortening the path while preserving its terminal residue.

**Theorem 1.3 (Shortest residue path length bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.shortest_residue_path_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.shortest_residue_path_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Minimal length and finite residue pigeonhole imply a path of length at most the modulus minus one.

**Theorem 1.4 (Exact residue weight bound and append step).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_bound_from_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_bound_from_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A residue path gives a representative below the quantitative threshold margin; the remainder is a nonnegative multiple of the selected positive coin.

**Theorem 1.5 (General gcd-one normalized coin conductor).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite positive-weight family of gcd one and weights bounded by W, every integer at or above (W minus one) times (W minus two) is a sum of family coins, with the low W cases included.

**Theorem 1.6 (Integral common-divisor coin threshold).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_integer_coin_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_integer_coin_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For original positive heights that equal a common positive divisor times the normalized weights, every divisible amount above the scaled threshold has an exact nonnegative integral combination.

**Theorem 1.7 (Large determinant grid without an assumed coin threshold).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_large_determinant_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_large_determinant_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proved general coin theorem supplies the preceding native simplex height condition, yielding exact stripe-grid feasibility at the sharp numerical bound under the lifted geometric certificates.

**Theorem 1.8 (Actual large-determinant capped categorical marginal table).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.actual_capped_marginal_large_determinant_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.actual_capped_marginal_large_determinant_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The grid conclusion is composed with the actual prior primitive-facet categorical lift. The produced integer table respects the scaled caps and all actual dependent owner marginals.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.actual_capped_marginal_large_determinant_grid`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_bound_from_one`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_coin_large_determinant_grid`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.normalized_integer_coin_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.residue_path_exists`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.shorten_residue_path`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor.shortest_residue_path_bound`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalSimplexHeightConductor](CategoricalSimplexHeightConductor.md)
