# Counting grouped traces

## Abstract

Two pair-avoiding classes with disjoint grouped traces need at least 34 points.

**Theorem 1.1 (Seventeen points per class).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupedTraces.grouped_traces_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupedTraces.grouped_traces_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pick one point from each of two distinct groups and a member avoiding both points. Its trace uses at least eight points in some group. One of the original groups is disjoint from that group and contributes eight more. The chosen point from the other original group lies outside both counted sets. Adding the bounds for two disjoint pools rules out a total of 32 points. The application to Research 23 assumes the group structure and trace bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupedTraces.grouped_traces_bound`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
