# Threshold witnesses

## Abstract

Residual weight bounds the number of blocks reaching a positive threshold.

**Theorem 1.1 (Counting truncated weight by points).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThresholdWitness.threshold_witness_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThresholdWitness.threshold_witness_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Removing a common point leaves disjoint sets. If the point belongs to the distinguished block, these sets also avoid that entire block. Dividing the available weight by the shortfall bounds the number of incidences. Truncating each point weight at the threshold preserves the required block minimum, so summing by points gives the claimed bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThresholdWitness.threshold_witness_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
