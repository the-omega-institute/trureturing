# From linearity to a bound on retained rows

## Abstract

Paired block incidences on five biplane supports.

**Theorem 1.1 (A matching at each incidence forces rectangle signs).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.paired_signs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.paired_signs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a matching for each supported entry in the retained rows. If a rectangle has even parity, a block on the first row and a block on the second share points from two distinct columns. Linearity excludes this even when extra incidences are allowed.

**Theorem 1.2 (At most 94 block slots under paired incidence containment).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.paired_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.paired_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any of the five explicit supports, retaining 48 or more rows would solve the rectangle equations after at most eight deletions. The deletion theorem therefore leaves at most 47 pairs.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.paired_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence.paired_signs`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BiplaneDeletion](BiplaneDeletion.md)
