# Counting the misses of a point of replication ten

## Abstract

A disjoint mate forces an exact incidence count for ten misses.

**Theorem 1.1 (Intersections outside the pencil).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus.mate_surplus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus.mate_surplus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any block outside the pencil meets at most ten pencil blocks. If it contains the mate, the disjoint partner reduces that limit to nine. Either way it meets the ten-set of other misses. Counting incidences gives a total of 110 for block count, intersection surplus and deficits from ten. At 104 or more blocks the ten-set bound limits surplus to two.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus.mate_surplus`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenSetSurplus](TenSetSurplus.md)
