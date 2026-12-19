# Distances between uncovered ten-sets

## Abstract

Two ten-cliques in the complement of a maximal packing cannot meet in three through seven points under the excess bound.

**Theorem 1.1 (Forbidden intersection sizes).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueDistanceGap.packing_ten_clique_distance_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueDistanceGap.packing_ten_clique_distance_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two ten-sets whose internal pairs are uncovered by an inclusion-maximal linear packing of eleven-sets on 112 points. Assume their union has total excess at most fourteen. The common part has a cost lower bound from its two smallest excesses. Each point of one difference must form a covered pair with some point of the other. The covered common-miss bound then charges the opposite difference for each light point. Combining the two estimates gives the distance restriction of Research 23 without specifying the size of the shadow support.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueDistanceGap.packing_ten_clique_distance_gap`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses](CoveredCommonMisses.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses](PackingCommonMisses.md)
