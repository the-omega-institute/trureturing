# A common exterior miss

## Abstract

An exterior point misses every light point in a mutually missed set of size five to ten.

**Theorem 1.1 (Covering the blocks disjoint from the set).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorMiss.common_exterior_miss`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorMiss.common_exterior_miss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a linear packing of 106 eleven-sets on 112 points, take a mutually missed set of size q containing a point of replication ten. Its twelve closed misses meet every block. The set itself meets at most ten times q blocks. If each of the remaining twelve minus q points covers some light point of the set, the common miss bound allows each to meet at most twelve minus q additional blocks. This accounts for fewer than 106 blocks for every q from five through ten.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorMiss.common_exterior_miss`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses](CoveredCommonMisses.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal](TwelvePointTransversal.md)
