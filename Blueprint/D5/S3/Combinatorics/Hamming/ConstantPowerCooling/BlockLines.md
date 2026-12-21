# Counting common points

## Abstract

Affine blocks and labeled lines.

**Theorem 1.1 (Fourteen lines from each pair of groups).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines.block_lines`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines.block_lines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume simultaneous affine coordinates with nonzero block slopes and offset sets of the Fano sizes. Each column and pair of offsets labels a line. A common point determines a unique such label, so line multiplicity equals the intersection size at each coordinate pair. If all cross-group intersections have size two, the lines form weighted double covers and the slope products agree up to sign.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/BlockLines.block_lines`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SignedProducts](SignedProducts.md)
