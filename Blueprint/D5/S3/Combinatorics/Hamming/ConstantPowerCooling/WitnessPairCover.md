# Pairs touching full points

## Abstract

An ordered pair cover supplies the edge inequality for irregular light costs.

**Theorem 1.1 (Allowing repeated traces).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover.witness_cost_from_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover.witness_cost_from_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count ordered pairs of distinct neighbors with at least one full endpoint. A cover gives a lower bound on their total count across traces. Subtracting twice the trace size minus two per trace leaves a nonpositive contribution from each ordinary trace. The remaining witness scores satisfy the edge inequality needed for both cost bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover.witness_cost_from_cover`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost](WitnessCost.md)
