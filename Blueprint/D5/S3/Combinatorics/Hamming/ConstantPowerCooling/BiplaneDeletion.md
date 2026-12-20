# Deleting rows of the five biplane supports

## Abstract

Rectangle obstructions after eight row deletions.

**Theorem 1.1 (At least one parity obstruction survives).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneDeletion.eight_deletions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneDeletion.eight_deletions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each support take a list of seventeen odd rectangle certificates, allowing repetition. Each used cell pairs with another occurrence in its certificate, so a signing must delete a row of each certificate. Each row hits at most two entries of the list. Eight deletions can therefore hit at most sixteen entries.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneDeletion.eight_deletions`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneParity](BiplaneParity.md)
