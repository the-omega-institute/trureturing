# Consecutive odd-slot certificate group 5

## Abstract

Consecutive odd-slot certificate group 5

**Theorem 1.1 (Every prime in the group has a smaller prime primitive root).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group05.group05_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group05.group05_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k<103340, if 3276803+2k is prime then it has a prime primitive root strictly below it. The exact multiplicative order is 3276803+2k−1. The proof uses the literal block-success certificate selected by the consecutive-slot index and applies checkBlock_sound. These group conclusions jointly supply the complete finite range consumed by erdos985_of_GRH.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/SmallPrimes/Groups/Group05.group05_sound`
- Dependency: [D5/S3/Arith/PrimitiveRoot/SmallPrimes/Checker](../Checker.md)
