# Joining partial rows

## Abstract

Complete candidate generation for cyclic rows.

**Theorem 1.1 (No compatible row is lost).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates.candidates_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates.candidates_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split the six translations into two triples. The fixed zero column belongs to the first half. For each allowed step triple, the dot product test forces the right residue to equal the complement of the left residue. Equal keys follow the same twelve binary partitions and survive the full equality check at the leaf. Thus every compatible row appears in the joined list.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCandidates.candidates_complete`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation](CyclicCorrelation.md)
