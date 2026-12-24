# Linear witness families

## Abstract

Linear blocks and point degrees give both irregular light cost bounds.

**Theorem 1.1 (From replication to pair coverage).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessLinear.witness_cost_from_linearity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessLinear.witness_cost_from_linearity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting a full point from its eleven incident blocks produces disjoint ten-sets covering all points except that point and the excluded light. Counting incidences gives the trace budget. Each pair of blocks shares at most one point, so the sum of the full trace sizes exceeds their union size by at most the number of block pairs. These estimates supply the hypotheses of the ordered pair argument.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessLinear.witness_cost_from_linearity`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover](WitnessPairCover.md)
