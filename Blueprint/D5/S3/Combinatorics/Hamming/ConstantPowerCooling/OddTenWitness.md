# Constructing a witness from odd point multiplicities

## Abstract

Ten points from six rows.

**Theorem 1.1 (Six odd-use rows yield a ten-point witness).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness.odd_ten_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness.odd_ten_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Label the six rows and group their ten triple points by incidence. Summing the pointwise counts gives the balance equations. The classification of triples identifies a relabelling of the ten columns. Each column occurs at an actual point, and distinct column signatures force the chosen points to be distinct.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness.odd_ten_witness`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile](SixRowProfile.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover](TenPointCover.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification](TripleClassification.md)
