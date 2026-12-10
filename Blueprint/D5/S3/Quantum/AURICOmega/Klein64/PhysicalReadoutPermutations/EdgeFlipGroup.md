# The group of realizable ordered-cell permutations

## Abstract

The group of realizable ordered-cell permutations

**Theorem 1.1 (The semidirect product acts faithfully on ordered cells).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/EdgeFlipGroup.physically_realizable_semidirect_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/EdgeFlipGroup.physically_realizable_semidirect_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the group of functions from unordered pairs of distinct labels to the cyclic group of order two. A label permutation acts on this group by pulling back the edge along the inverse label permutation.

The semidirect product acts injectively on the ordered cells. Its image consists precisely of the readout permutations realizable on every input density.

There are two choices for each unordered pair of distinct labels. In dimension d the order of the full group is d factorial times two to the power d choose two.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/EdgeFlipGroup.physically_realizable_semidirect_product`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations](../PhysicalReadoutPermutations.md)
