# Excluding a triangle

## Abstract

Four incompatible cyclic rows.

**Theorem 1.1 (The normalized four-row obstruction).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicExclusion.four_row_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicExclusion.four_row_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base row fixes the first family of differences. Generate all three remaining families by complementary residues. Pack dot products into separate blocks of 56 bits. A bound on each product sum rules out carries between blocks, and folding at 28 bits marks every compatible pair. Bisect the marked positions and check that each possible edge between the first two families has no common neighbor in the third. The kernel verifies all six step orders.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicExclusion.four_row_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates](CyclicCandidates.md)
