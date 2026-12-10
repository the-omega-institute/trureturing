# An impossible ordered-cell relabeling attains the sharp probe distance

## Abstract

An impossible ordered-cell relabeling attains the sharp probe distance

**Theorem 1.1 (Swapping two incident edges attains the independent-output bound).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In any finite dimension at least three, there is an invalid permutation obtained by exchanging both directions of two edges with a common endpoint. For each basis or balanced-pair probe there is a density output at total variation distance at most one minus the square root of three divided by two from the permuted target.

The unchanged probes use their original density. Each changed probe uses a positive matrix on the three involved labels with a rank-one block on the displaced edge. Normalization preserves the readout. That output gives equality in total variation.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment.attains_all_probes`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation](../ProbeSeparation.md)
