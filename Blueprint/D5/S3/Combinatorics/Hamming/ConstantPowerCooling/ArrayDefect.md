# The array defect identity

## Abstract

Missing row-column intersections and unused points have a fixed total.

**Theorem 1.1 (Counting traces on 101 points).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ArrayDefect.array_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ArrayDefect.array_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fourteen traces and the separate nine-set give 149 incidences. Each nonempty row-column intersection contributes exactly one double count. Disjointness within each family makes these points distinct. Subtracting the 101 available points gives 48, so the number of missing intersections plus the number of unused points equals the grid size minus 48.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ArrayDefect.array_defect`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
