# Concentration of uncovered pairs

## Abstract

Double blocks limit the number of outside points missed by full points.

**Theorem 1.1 (One outside miss per double block).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FullMissConcentration.full_miss_concentration`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FullMissConcentration.full_miss_concentration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the twelve-point configuration of Research 23, a point of replication eleven missing an outside point lies on a double block. Every block disjoint from that double contains the missed point. Two distinct light points with no covered neighbors in the set supply two distinct disjoint partners, whose intersection has size at most one. Thus two or three doubles allow at most two or three such outside points, respectively.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FullMissConcentration.full_miss_concentration`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal](TwelvePointTransversal.md)
