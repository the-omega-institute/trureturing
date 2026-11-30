# Qubit projective simulation

## Abstract

Qubit projective simulation.

**Definition 1.1 (Local projective mixtures).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.Simulable`

*Formalization.* `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.Simulable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A mixture uses nonnegative branch weights summing to one. Each branch measures a unit Bloch axis and follows either outcome with an arbitrary stochastic law over the recorded labels.

**Definition 1.2 (Independent local realization).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.Realizable`

*Formalization.* `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.Realizable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A single two-qubit density state and two local mixtures produce the joint probability entrywise by the Born rule on the tensor product of the effective effects.

**Theorem 1.3 (Antipodal projectors).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.projector_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.projector_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every unit Bloch axis, the two matrices are Hermitian idempotents with sum equal to identity.

**Theorem 1.4 (Centered Pauli covariance).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.centered_pauli_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.centered_pauli_bound` (`✓ std3`). ∎

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

For any two-qubit density state and any real three-dimensional Pauli directions, the absolute centered correlation is bounded by the product of the Euclidean lengths.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.Realizable`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.Simulable`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.centered_pauli_bound`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.projector_pair`
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../../Foundation/FiniteStateChannel.md)
- Dependency: [D5/S3/Quantum/Measurement/Bloch/QubitBloch](../Bloch/QubitBloch.md)
