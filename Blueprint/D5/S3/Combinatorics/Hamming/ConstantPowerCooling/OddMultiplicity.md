# Odd point multiplicities

## Abstract

A parity obstruction for binary signings.

**Theorem 1.1 (Summing signed incidences).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.signing_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.signing_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the double sum, each pair of distinct rows contributes one modulo two. The diagonal contributes the sum of the individual row signs.

**Theorem 1.2 (Even pair count).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.odd_pair_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.odd_pair_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If each used point has odd multiplicity, each incidence sign occurs an odd number of times in the double sum. This leaves precisely the diagonal sum, so the number of unordered pairs is even.

**Theorem 1.3 (Six and seven rows).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.six_seven_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.six_seven_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Six rows give fifteen pairs and seven give twenty-one. Both counts are odd, ruling out any signing satisfying the pair equations when all used points have odd multiplicity.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.odd_pair_count`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.signing_sum`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity.six_seven_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction](SixRowObstruction.md)
