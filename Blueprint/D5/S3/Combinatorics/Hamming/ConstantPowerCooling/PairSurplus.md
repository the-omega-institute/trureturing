# Counting neighbors in a missed set

## Abstract

A covered pair forces surplus in block intersections.

**Theorem 1.1 (Charging the neighbors of a covered pair).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus.covered_pair_surplus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus.covered_pair_surplus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From each block meeting either endpoint, remove the first endpoint it contains. The remaining intersections cover the second endpoint and every other neighbor except possibly the first endpoint. An outside common miss compensates for that endpoint when applying the common-miss bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus.covered_pair_surplus`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses](CoveredCommonMisses.md)
