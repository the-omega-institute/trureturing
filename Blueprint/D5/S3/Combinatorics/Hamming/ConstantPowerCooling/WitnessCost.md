# Irregular light witnesses

## Abstract

The corrected edge inequality forces two lower bounds on irregular light costs.

**Theorem 1.1 (Low cost forces a unique witness).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost.irregular_witness_cost`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost.irregular_witness_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Linear lower bounds on the two quadratic costs exclude four witnesses. Two or three witnesses require at least eight full neighbors, but their pair constraints then preclude the required edge count. For a single witness the corrected edge inequality gives the five cost tiers.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost.irregular_witness_cost`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
