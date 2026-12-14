# A twelve-point transversal

## Abstract

A point of replication ten can force a twelve-point set to meet every block.

**Theorem 1.1 (Every block meets the set).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.light_point_transversal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.light_point_transversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On 112 points take a linear packing of eleven-sets. Suppose a point in the twelve-point set lies on ten blocks and has no covered neighbor in the set. Those ten blocks cover all hundred outside points. A block avoiding the set could take at most one point from each of the ten blocks, contradicting its size.

**Theorem 1.2 (Counting single and double intersections).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.transversal_incidence_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.transversal_incidence_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose each of 106 blocks meets the set in at most two points. If m meet it twice, then 106 minus m meet it once and the excess sum on the set is fourteen minus m. For each outside point the number of misses in the set plus its replication and its incident double count equals twelve. Research 23 uses the cases m = 2 and m = 3.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.light_point_transversal`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.transversal_incidence_counts`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
