# Partial classification of quotient rows

## Abstract

A conditional bound for packings with a free involution.

**Theorem 1.1 (Excluding a full packing under the row cover hypothesis).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.exclude_full`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.exclude_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every quotient design with the specified parameters contains at least 48 rows from one listed support under a common column labelling. Choose a lift of each labelled orbit. Applying the involution to an incidence gives its paired incidence. The paired bound permits only 47 rows.

**Theorem 1.2 (The conditional 102-block bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.orbit_cover_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.orbit_cover_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Point degrees bound the family size by 112. Odd block size forces the blocks into pairs. Above 102 there are at least 104 blocks and an invariant completion exists, contradicting the preceding exclusion under the same row cover hypothesis.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.exclude_full`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.orbit_cover_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient](InvolutionQuotient.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence](PairedIncidence.md)
