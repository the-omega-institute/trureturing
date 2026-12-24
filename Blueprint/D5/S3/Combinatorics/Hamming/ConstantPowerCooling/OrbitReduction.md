# Choosing coordinates

## Abstract

From a fixed point to cyclic rows.

**Theorem 1.1 (Power charts and exterior representatives).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitReduction.orbit_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitReduction.orbit_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonidentity element has order seven. Its powers give additive coordinates for the action. A fixed point rules out empty traces, so the two exterior partitions provide representatives in every fiber. Pulling offsets back along the power bijection preserves cardinalities. The intersection formula then applies to every choice of moving point representatives.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitReduction.orbit_reduction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences](OrbitDifferences.md)
