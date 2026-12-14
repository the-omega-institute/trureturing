# A perfect matching between pencils

## Abstract

Disjointness pairs the members of two ten-block pencils.

**Theorem 1.1 (Unique partners in both directions).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching.pencil_matching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching.pencil_matching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a block in one pencil. The opposite traces on it are pairwise disjoint and each contains at most one point. Their union has nine points, so exactly nine of the ten opposite blocks meet the fixed block. This leaves a unique disjoint partner. Exchanging the pencils gives uniqueness in both directions.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilMatching.pencil_matching`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
