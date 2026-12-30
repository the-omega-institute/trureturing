# Sharp residue mechanisms for integral simplex scale spectra

## Abstract

CategoricalFareyResidueConductor

Two quantitative mechanisms for the universal Farey positive-scale spectrum are proved here against the actual normalized coin and lifted simplex stripe interfaces. The first improves the residue-word length for gcd-one coin families with no coprime pair by splitting the modulus into a cyclic quotient and its subgroup. The second reflects the literal fractional ray coefficients of an integral target to reduce an even residue height. Both produce actual integral points in the stripe chamber at the improved thresholds, not merely estimates on a separate scalar model. Establishing the complete all-determinant Farey equivalence from terminal chamber geometry and the Farey scale lower bounds is a separate theorem and is not claimed by this module.

**Theorem 1.1 (Exact two-stage residue path).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_residue_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_residue_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the existing shortest path modulo the gcd, then a coprime multiplication in the residual quotient to obtain an actual list of coin indices modulo the original coin. Its length is at most g−1 plus a/g−1.

**Theorem 1.2 (Actual two-stage coin completion).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_coin_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_coin_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit word-length bound and maximal coin bound give a representable height: the constructed residue representative cannot exceed the target, because their difference is divisible by the starting coin. Append actual copies of that coin.

**Theorem 1.3 (Proper nontrivial gcd halves the path bound).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.proper_gcd_half_length`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.proper_gcd_half_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the nontrivial gcd and its quotient equals the original modulus. Both factors are at least two, giving the exact half-length inequality.

**Theorem 1.4 (Improved gcd-one numerical semigroup conductor).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_coin_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_coin_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive coins of total gcd one but no coprime pair, find a coin with a proper nontrivial gcd against a selected coin. The two-stage path argument yields an actual coin list whenever the height is at least floor(W squared / 2)−W+1.

**Theorem 1.5 (Actual gcd-one simplex stripe grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_simplex_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_simplex_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The independently proved improved coin conductor supplies nonnegative coefficients of the original integral lifted rays at the prescribed height; the prior actual ray-combination theorem then supplies the stripe lattice point.

**Theorem 1.6 (Reflected integral even-height representative).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.reflected_even_height_representative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.reflected_even_height_representative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Floor the actual existing real ray coordinates for both the integral target and its negative. The two fractional coefficient vectors sum coordinatewise to at most one; both representative heights have the target parity, and the smaller is at most half the sum of the ray heights.

**Theorem 1.7 (Improved actual even-height simplex grid).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.even_height_simplex_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.even_height_simplex_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonsingular integral lifted-ray panel spans the ambient integer target over the reals. Use the reflected even residue representative and the existing normalized coin conductor; the remaining even height meets its threshold at the stated improved scale, giving an actual integral stripe grid.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.even_height_simplex_grid`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_coin_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.no_coprime_pair_simplex_grid`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.proper_gcd_half_length`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.reflected_even_height_representative`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_coin_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyResidueConductor.two_stage_residue_bound`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalNormalizedCoinConductor](CategoricalNormalizedCoinConductor.md)
