# Deriving the pencil conditions

## Abstract

A free involution gives an extension at a point of replication ten.

**Theorem 1.1 (Disjoint mates and ten misses).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension.free_involution_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension.free_involution_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A free involution pairs all points of any invariant set, so no eleven-set is invariant. Linearity then makes each block disjoint from its image. The marked point and its mate each lie in ten blocks. Each of the ten other misses lacks both its own mate and the marked point as neighbors, so its replication is at most ten. The pencil extension now applies.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension.free_involution_extension`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilExtension](PencilExtension.md)
