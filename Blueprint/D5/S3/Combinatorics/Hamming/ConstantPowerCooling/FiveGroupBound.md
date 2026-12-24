# Five light neighborhoods

## Abstract

Weighted pair counts rule out five groups satisfying the light neighborhood bounds.

**Theorem 1.1 (Counting repeated heavy points).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveGroupBound.five_group_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveGroupBound.five_group_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each heavy point count how many of the five groups contain it. A quadratic correction vanishes at multiplicities two and three. Summing it bounds the number of repeated labels and restricts the possible group sizes. In every remaining case the required shared weight exceeds the upper bound obtained by counting pairs at each point.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveGroupBound.five_group_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
