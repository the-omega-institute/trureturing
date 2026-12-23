# Local conditions and cross-group pairs

## Abstract

A cyclic exterior matrix.

**Theorem 1.1 (The zero-split witness).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness.exterior_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness.exterior_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the cyclic Fano difference set with offsets zero, one and three. In those blocks add translations by one, two and three respectively to the identity matching. Each translation visits all seven indices. The local row and column intersections are one, but index-zero rows from distinct groups meet in seven exterior points. This violates the required cross-group intersection of two.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness.exterior_witness`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors](ExteriorFactors.md)
