# Exact growing-alphabet Stirling fibre inverse

## Abstract

StirlingAlphabetDiameterInverse

Prefix saturation forces the complete suffix. The fixed prefix multiset and bridge order determine the first six preferences, then the remaining bridge chain is fixed. The fibre consists exactly of the two displayed actual Stirling permutations at every order at least five.

**Theorem 1.1 (Exact ascending prefix bridge chain).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_bridge_projection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_bridge_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting the two closed pairs from every fibre prefix gives the prescribed increasing chain.

**Theorem 1.2 (Complete two-word fibre at every order).**

Lean statement: `D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_fibre_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_fibre_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual Stirling predicate and exact displacement formula characterize precisely word A and word B without bounded-order testing.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_bridge_projection`
- Truth anchor: `D5/S3/Combinatorics/Parking/StirlingAlphabetDiameterInverse.diameter_fibre_exact`
- Dependency: [D5/S3/Combinatorics/Parking/StirlingAlphabetDiameter](StirlingAlphabetDiameter.md)
