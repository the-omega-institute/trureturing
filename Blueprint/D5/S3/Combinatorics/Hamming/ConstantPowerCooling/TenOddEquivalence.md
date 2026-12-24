# Recognizing the six rows

## Abstract

Ten-point witnesses and odd multiplicities.

**Theorem 1.1 (The pair intersection bound forces odd multiplicities).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.ten_implies_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.ten_implies_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When two distinct rows meet in at most two points, every pair of witness rows already shares its two prescribed points. Each named point therefore occurs three times among the six rows. Every other used point occurs once.

**Theorem 1.2 (Equivalence for a biplane).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.ten_iff_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.ten_iff_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a symmetric 2-(56,11,2) design a ten-point witness exists exactly when some six rows use every point in their union an odd number of times.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.ten_iff_odd`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenOddEquivalence.ten_implies_odd`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness](OddTenWitness.md)
