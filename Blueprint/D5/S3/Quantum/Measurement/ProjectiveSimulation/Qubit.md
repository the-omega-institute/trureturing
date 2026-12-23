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

**Theorem 1.4 (Equivalence with arbitrary finite qubit PVM mixtures).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.simulable_iff_general`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.simulable_iff_general` (`✓ std3`). ∎

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

Finite qubit PVMs with stochastic postprocessing give exactly the same effects as mixtures of two antipodal projectors with stochastic postprocessing. A projection of rank two is the identity and can use the same readout for both antipodal outcomes. Two projections of rank one are complementary. Zero projections contribute zero.

**Theorem 1.5 (Centered Pauli covariance).**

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
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit.simulable_iff_general`
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../../Foundation/FiniteStateChannel.md)
- Dependency: [D5/S3/Quantum/Information/ActualPureQubitGeometry](../../Information/ActualPureQubitGeometry.md)
- Dependency: [D5/S3/Quantum/Measurement/Bloch/QubitBloch](../Bloch/QubitBloch.md)
