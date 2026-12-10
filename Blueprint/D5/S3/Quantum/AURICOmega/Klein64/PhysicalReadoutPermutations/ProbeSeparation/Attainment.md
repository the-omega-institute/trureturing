# An impossible ordered-cell relabeling attains the sharp probe distance

## Abstract

An impossible ordered-cell relabeling attains the sharp probe distance

**Theorem 1.1 (The exact errors for a prescribed pair of exchanged edges).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes_of_labels`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes_of_labels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose three distinct labels x, y, z. Exchange the entire edges xy and xz. For each basis or balanced-pair probe there is a density whose readout has total variation exactly one minus half the square root of three for the probes on xy and xz, and zero for each other probe.

**Theorem 1.2 (Swapping two incident edges attains the independent-output bound).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In any finite dimension at least three, there is an invalid permutation obtained by exchanging both directions of two edges with a common endpoint. For each basis or balanced-pair probe there is a density with total variation exactly one minus half the square root of three on the two exchanged edges, and zero on each other probe.

The unchanged probes use their original density. Each changed probe uses a positive matrix on the three involved labels with a rank-one block on the displaced edge. Normalization preserves the readout. That output gives equality in total variation.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes_of_labels`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation](../ProbeSeparation.md)
