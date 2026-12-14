# A unique residual block

## Abstract

Two exterior pencils leave a unique block containing all residual misses.

**Theorem 1.1 (Counting the blocks outside both pencils).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock.unique_residual_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock.unique_residual_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among sixteen blocks the two pencils have exactly one common block by linearity. Their combined excess is at least four, leaving at least one block outside both. Every such block contains the same two distinct residual misses, so linearity allows just one. Counting the union gives combined excess four.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock.unique_residual_block`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
