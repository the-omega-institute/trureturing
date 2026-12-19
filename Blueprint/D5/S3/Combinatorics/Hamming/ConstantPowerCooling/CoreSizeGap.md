# Excluding intermediate core sizes

## Abstract

The common core in the nineteen-point configuration cannot have three through seven points.

**Theorem 1.1 (A gap under the fourteen-unit excess bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreSizeGap.packing_core_size_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreSizeGap.packing_core_size_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the simultaneous extension structure from Research 23 and an excess budget of fourteen on the maximum-clique union. In each of the core and extension sets the two smallest excesses have a product lower bound from their common misses. For intermediate core sizes the remaining budget forces a point of zero excess in the rest of the union. The covered pair bound makes this point an additional miss of the cheapest extension point, and when needed of the second cheapest as well. This violates either the degree count or the common-miss bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreSizeGap.packing_core_size_gap`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses](CoveredCommonMisses.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses](PackingCommonMisses.md)
