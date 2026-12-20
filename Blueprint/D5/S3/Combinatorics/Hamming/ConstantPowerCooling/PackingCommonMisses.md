# Common nonneighbors in a uniform packing

## Abstract

The two replication numbers bound the common nonneighbors of an uncovered pair.

**Theorem 1.1 (Counting intersections of incident blocks).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.packedGraph_common_misses`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.packedGraph_common_misses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let x and y be distinct points lying in no common block. The blocks have size k and any two distinct blocks intersect in at most one point. Each common neighbor lies in the intersection of a block through x and a block through y. The number of common neighbors is therefore at most the product of the replication numbers. By inclusion and exclusion, any set of common nonneighbors plus the two degrees has size at most the number of points plus that product. Each degree equals (k - 1) times the corresponding replication number.

**Theorem 1.2 (The bound for eleven-element blocks on 112 points).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.packedGraph_common_misses_112`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.packedGraph_common_misses_112` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the replication numbers are ten minus a and ten minus b for natural a and b, the common nonneighbors number at most twelve plus the product of a and b. The count may include x and y. Research 23 applies this estimate to unions of exceptional members containing the pair.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.packedGraph_common_misses`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.packedGraph_common_misses_112`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
