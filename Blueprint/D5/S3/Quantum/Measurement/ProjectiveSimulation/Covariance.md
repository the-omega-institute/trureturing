# Projective-simulation covariance

## Abstract

Projective-simulation covariance.

**Definition 1.1 (Covariance of encoded outcomes).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.outcomeCovariance`

*Formalization.* `D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.outcomeCovariance` (`✓ std3`).

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

For each pair of coordinates, subtract the product of the two probability marginals from every joint probability and sum against the two encoded coordinates.

**Theorem 1.2 (Covariance bound for projective simulation).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.projective_covariance_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.projective_covariance_bound` (`✓ std3`). ∎

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

For any finite label set, common encoding in three real coordinates and nonnegative diameter upper bound D, any joint distribution produced by independently mixed projective-simulable qubit measurements on a shared two-qubit state has a square-root singular-value sum at most D/2. The local trace norms are bounded by convexity. The centered Pauli matrix is contractive, and finite Schatten Hölder bounds the product.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.outcomeCovariance`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance.projective_covariance_bound`
- Dependency: [D5/S3/Quantum/Entanglement/Witness/CorrelationMinorNormExterior](../../Entanglement/Witness/CorrelationMinorNormExterior.md)
- Dependency: [D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit](Qubit.md)
