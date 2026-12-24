# The three-center obstruction

## Abstract

Single-center traces admit too few double incidences for either three-center profile.

**Theorem 1.1 (A maximum-degree bound on witnesses).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SingleTraceBound.three_center_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SingleTraceBound.three_center_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a trace with the most witnesses. Its neighboring traces share no witness because nine forbidden points leave only one possible contact on the chosen trace. The remaining traces therefore cover every witness. The resulting product bound permits at most 56 witnesses for fifteen traces and 42 for thirteen, below both required counts.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SingleTraceBound.three_center_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
