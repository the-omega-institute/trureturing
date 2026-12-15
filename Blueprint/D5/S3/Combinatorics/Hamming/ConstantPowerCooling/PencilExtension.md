# Extending a packing with an involution

## Abstract

A saturated pencil admits two disjoint new eleven-sets.

**Theorem 1.1 (The ten misses and their images).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension.pencil_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension.pencil_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every block through the mate hits the ten misses. Linearity makes those intersections disjoint, so they cover the ten-set. Zero surplus allows adjoining the marked point to the ten-set, and symmetry gives the same intersection bound for its image. The image contains the mate and hence cannot contain any of the ten misses.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension.pencil_extension`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilSaturation](PencilSaturation.md)
