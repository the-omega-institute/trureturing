# Alternating along two matchings

## Abstract

Affine matching cycles.

**Theorem 1.1 (One alternating fourteen-cycle).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle.affine_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle.affine_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two disjoint affine matchings over F7 have equal slopes and distinct offsets. Alternating one matching forward and the other backward translates the row coordinate by a fixed nonzero amount. The seven translated positions are distinct and the next step returns, giving one alternating fourteen-cycle. Thus a split C6 plus C8 block cannot have simultaneous affine coordinates.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle.affine_cycle`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines](BlockLines.md)
