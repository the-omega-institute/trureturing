# Local witnesses and full labellings

## Abstract

Transporting six-row obstructions with ten point labels.

**Theorem 1.1 (Ten labels suffice).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.ten_iff_six`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.ten_iff_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend ten distinct labels to all 56 points by a permutation. The remaining columns have no marked incidences. Conversely restrict the full labelling to the first ten points.

**Theorem 1.2 (Transport through incidence containment).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.transport_ten`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.transport_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compose the six row indices and ten column indices verified for each listed support with the given injections. The resulting maps preserve all thirty required incidences.

**Theorem 1.3 (The conditional bound of 102 blocks).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.ten_cover_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.ten_cover_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assuming the local witness exists for every candidate quotient, the equivalence supplies the six-row hypothesis and hence the packing bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.ten_cover_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.ten_iff_six`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.transport_ten`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction](SixRowObstruction.md)
