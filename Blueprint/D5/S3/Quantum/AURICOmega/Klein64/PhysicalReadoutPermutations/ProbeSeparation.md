# Sharp lower bound for impossible ordered-cell relabelings

## Abstract

Sharp lower bound for impossible ordered-cell relabelings

**Theorem 1.1 (The four images of a balanced probe).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.pair_placement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.pair_placement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose distinct labels i and j. The balanced-pair probe has probability one quarter at the images of the two diagonal cells and the two directions of the edge joining i and j. It has zero mass at every other cell for any cell permutation.

**Theorem 1.2 (A single probe separates each invalid permutation from every density output).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.invalid_has_failing_probe`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.invalid_has_failing_probe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a permutation of ordered cells cannot be realized for every input density, some basis or balanced-pair probe has a permuted target at total variation distance at least one minus the square root of three divided by two from every output density.

A misplaced basis cell, a split edge or an edge disjoint from the two diagonal labels each gives a bound of at least one quarter. If the displaced edge shares one diagonal endpoint, the event bounds and its positive two-by-two minor give the sharp constant.

**Theorem 1.3 (The uniform square-support law is a physical probe).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.probe_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.probe_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a nonempty set of labels, the normalized rank-one superposition has squared-modulus readout uniform on the ordered pairs of those labels and zero on all other ordered cells.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.invalid_has_failing_probe`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.pair_placement`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation.probe_density`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations](../PhysicalReadoutPermutations.md)
- Dependency: [D5/S3/TotalVariation/Metric](../../../../TotalVariation/Metric.md)
