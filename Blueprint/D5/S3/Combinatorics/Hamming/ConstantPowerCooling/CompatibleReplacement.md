# A compatible packing replacement

## Abstract

Light points give a disjoint ten-set and nine-set compatible with the other classes.

**Theorem 1.1 (Excluding other members from eight light points).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompatibleReplacement.compatible_replacement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompatibleReplacement.compatible_replacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the light point assumptions of Research 23, each exterior point has only twelve closed misses. A second nine-set through it would require at least seventeen. A further light point missing all seven exterior points also cannot participate, since the other members avoid those seven points. This leaves at most one intersection with the replacement nine-set. The application uses points outside the original support and assumes the configuration supplied by the finite checks.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompatibleReplacement.compatible_replacement`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
