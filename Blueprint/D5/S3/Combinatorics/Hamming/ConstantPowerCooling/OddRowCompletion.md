# Odd positive multiplicities

## Abstract

Completing a family by one row.

**Theorem 1.1 (Which rows complete the family).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.odd_insert_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.odd_insert_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among the points already used, the additional row must contain exactly those of even multiplicity. Any newly used point occurs once, so the condition also suffices.

**Theorem 1.2 (Uniqueness for nonempty biplane subfamilies).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.odd_completion_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.odd_completion_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a symmetric 2-(56,11,2) design two successful candidates agree on any selected row. Its two common points with one candidate would then lie in three rows if the candidates differed.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.odd_completion_unique`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion.odd_insert_iff`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity](OddMultiplicity.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns](QuotientColumns.md)
