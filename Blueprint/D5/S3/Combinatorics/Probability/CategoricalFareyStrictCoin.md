# Strict improvement of the noncoprime-pair coin conductor

## Abstract

CategoricalFareyStrictCoin

For positive gcd-one coin families with no coprime pair, the selected modulus can be strictly below the stated maximal coin bound, and the latter is at least four. This saves one further unit in the previously proved two-stage residue conductor. The result is attached to the actual nonnegative combination of original lifted stripe rays.

**Theorem 1.1 (Strict improved coin completion).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_coin_conductor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_coin_conductor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all coins equalled the bound then the total gcd would not be one. A strictly smaller modulus, proper nontrivial gcd and the earlier two-stage residue bound provide an actual coin list at height floor(W squared / 2)−W.

**Theorem 1.2 (Actual stripe grid at the strict improved threshold).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_simplex_grid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_simplex_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Turn the constructed coin list into nonnegative integral ray coefficients. Their actual original integral lifted-ray sum gives a grid point at the demanded height.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_coin_conductor`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_simplex_grid`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor](CategoricalFareyTerminalConductor.md)
