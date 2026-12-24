# Counting intersections of four rows

## Abstract

A four-row invariant of biplane supports.

**Theorem 1.1 (Row order preserves the count).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_perm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count quadruples of distinct row positions with all triple intersections nonempty and the fourfold intersection empty. Exchanging adjacent rows preserves the score and the count.

**Theorem 1.2 (Column relabelling preserves the count).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A permutation of bit positions transports intersections and preserves emptiness, so every quadruple keeps its score.

**Theorem 1.3 (Five distinct counts).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_values`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The five explicit supports give 630, 278, 174, 342 and 234 quadruples respectively. The invariant distinguishes these representatives. Completeness of the classification is a separate question.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_columns`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_perm`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount.four_values`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneParity](BiplaneParity.md)
