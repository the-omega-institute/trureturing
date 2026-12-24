# Counting points for a two-block extension

## Abstract

A second moment bound supplies points of replication ten.

**Theorem 1.1 (Counting points of replication ten).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.replication_ten_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.replication_ten_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each block has a disjoint partner, so its replication sum is at most the block count plus nine. Summing gives an upper bound on the second moment. Every replication other than ten contributes at least one to the sum of squared deviations from ten.

**Theorem 1.2 (An extension without a marked point).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.free_involution_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.free_involution_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A free involution cannot preserve an odd block. Each block is therefore disjoint from its image by linearity. For 104 through 111 blocks the count provides a point of replication ten, giving a disjoint pair of new blocks.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.free_involution_pair`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.replication_ten_count`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension](FreeInvolutionExtension.md)
