# Six rows and ten columns

## Abstract

A common six-row obstruction to free involution lifts.

**Theorem 1.1 (A common six-row pattern).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.common_pattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.common_pattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the five supports has the same submatrix on six rows and ten columns. The explicit relabellings check all sixty entries in each support.

**Theorem 1.2 (Fifteen rectangle equations contradict parity).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.six_inconsistent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.six_inconsistent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each row pair yields one rectangle. Each used cell occurs twice in the fifteen equations. Their sum in the field of two elements is both zero and one.

**Theorem 1.3 (Excluding a full packing under local coverage).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.exclude_six_full`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.exclude_six_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every candidate quotient contains the thirty marked incidences. Lifting the labelled point and block orbits would give signs on the six rows, contradicting parity.

**Theorem 1.4 (A conditional bound of 102 blocks).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.six_cover_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.six_cover_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The block count is even and at most 112. Above 102, invariant completion gives a full packing, excluded under the same local coverage assumption.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.common_pattern`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.exclude_six_full`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.six_cover_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.six_inconsistent`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover](OrbitCover.md)
