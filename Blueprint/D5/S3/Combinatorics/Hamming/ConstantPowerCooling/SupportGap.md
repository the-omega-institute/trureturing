# Counting the second neighborhood

## Abstract

Edge counts in incidence supports.

**Theorem 1.1 (The branching threshold).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SupportGap.support_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SupportGap.support_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose every active row contains at least two columns, each used column belongs to another row, and two distinct rows share at most one column. A row of degree d has at least d distinct other rows meeting it. Summing degrees gives at least three times d edges. Below nine edges every active row has degree two, so the total is zero, six or eight. In a universe of 21 positions this leaves at most 13 complementary positions, or exactly 15 or 21.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SupportGap.support_gap`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors](ExteriorFactors.md)
