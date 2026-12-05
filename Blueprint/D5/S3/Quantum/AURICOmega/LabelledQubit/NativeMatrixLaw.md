# Closure of the co-moving matrix families

## Abstract

Dephasing in the observed frame followed by trace-normalized squaring carries each signed Bloch preparation to the density of its next signed vector.

**Theorem 1.1 (Positivity and trace at every finite time).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.matrixOrbit_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.matrixOrbit_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each row sequence, each of the six families and each initial vector of squared radius at most one, every matrix iterate is the prepared density of the signed vector at that time. The vector stays in the ball and the density stays positive semidefinite with trace one. This includes the center and the boundary.

**Theorem 1.2 (Critical trace purity from native addresses).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.native_matrix_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.native_matrix_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prior inverse frame and any fixed nonzero vector in the ball, almost surely under the independent uniform addresses all six families stay positive semidefinite with unit trace. The trace of the squared co-moving density has lower limit one quarter, upper limit one half and time mean tending to one quarter.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.matrixOrbit_closed`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeMatrixLaw.native_matrix_purity`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalLimits](PhysicalLimits.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw](UniformGateLaw.md)
