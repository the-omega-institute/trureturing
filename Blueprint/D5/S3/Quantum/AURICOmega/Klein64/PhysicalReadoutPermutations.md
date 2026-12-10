# Physical permutations of squared-modulus readouts

## Abstract

Physical permutations of squared-modulus readouts

**Theorem 1.1 (Which ordered-cell permutations admit a density output).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.realizable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.realizable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every input density the output is a density with the prescribed permutation of its squared-modulus readout exactly when the diagonal slots give one common basis permutation and the off-diagonal slots have the corresponding unordered endpoints.

The basis probe forces each diagonal slot to remain diagonal. A balanced pair probe forces every off-diagonal output slot to use the two image labels. Basis conjugation produces the desired readouts, and the two orientations of each unordered edge have equal weights.

**Theorem 1.2 (Fixed ordered cells under a permutation whose cube is the identity).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.fixed_cell_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.fixed_cell_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the cell permutation uses the same basis permutation at both endpoints, allowing directions of unordered edges to reverse. If its cube is the identity, a cell is fixed exactly when its two basis labels are fixed. The cube condition rules out reversing the two directions of an edge whose endpoints are fixed. The number of fixed ordered cells is the square of the number of fixed basis labels.

**Theorem 1.3 (Fixed slots of a realizable permutation on eight labels).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.realizable_order_three_fixed_slots`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.realizable_order_three_fixed_slots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On eight labels a realizable permutation whose cube is the identity fixes four, twenty-five, or sixty-four ordered slots. Its basis permutation consists of fixed points and disjoint three-cycles.

**Theorem 1.4 (A uniform pure probe on a label set).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.uniform_probe_entries`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.uniform_probe_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each nonempty finite set of labels, there is a positive semidefinite, trace-one probe with entries equal to the reciprocal set size on its Cartesian square. All other entries are zero.

**Theorem 1.5 (A density has strictly positive purity).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.density_purity_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.density_purity_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A trace-one positive semidefinite matrix is nonzero, so its squared Frobenius norm and the real trace of its square are positive.

**Theorem 1.6 (Reversing a cell preserves its readout).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.readout_eq_reversed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.readout_eq_reversed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two orientations of a cell have equal normalized squared-entry weights for a positive semidefinite matrix.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.density_purity_positive`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.fixed_cell_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.readout_eq_reversed`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.realizable_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.realizable_order_three_fixed_slots`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations.uniform_probe_entries`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum](HellingerReadout/Optimum.md)
