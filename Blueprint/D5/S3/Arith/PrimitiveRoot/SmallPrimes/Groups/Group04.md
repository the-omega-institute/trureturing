# Consecutive odd-slot certificate group 4

## Abstract

Consecutive odd-slot certificate group 4

**Theorem 1.1 (Every prime in the group has a smaller prime primitive root).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group04.group04_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group04.group04_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k<327680, if 2621443+2k is prime then it has a prime primitive root strictly below it. The exact multiplicative order is 2621443+2k−1. The proof uses the literal block-success certificate selected by the consecutive-slot index and applies checkBlock_sound. These group conclusions jointly supply the complete finite range consumed by erdos985_of_GRH.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group04.group04_sound`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker](../Checker.md)
