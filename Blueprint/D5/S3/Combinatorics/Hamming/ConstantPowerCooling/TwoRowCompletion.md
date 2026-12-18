# Unordered pairs of additional rows

## Abstract

Completing four biplane rows.

**Theorem 1.1 (At most two completions).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion.two_row_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion.two_row_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix four rows in a symmetric 2-(56,11,2) design. If a completion exists, one old row has four points of even old multiplicity. Each completion pairs those points. Two already occur together in another old row, so they cannot be paired. The partner of one of them determines one new row by column intersections and the other by single-row uniqueness.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion.two_row_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion](OddRowCompletion.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile](SixRowProfile.md)
