# Triangular endpoint average on the central-defect path

## Abstract

Triangular endpoint average on the central-defect path

**Theorem 1.1 (Reflected matrix transition).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.reflected_triangular_average`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.reflected_triangular_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite real symmetric matrix with involutive reflection symmetry and with |λᵢ−λⱼ| ≥ δ > 0 for every two distinct eigenvalue indices i and j, the triangular mean squared norm of the actual matrix exponential entry between a coordinate and its reflection is at least (1−ε) divided by the dimension when ε > 0 and T ≥ π/(δ√ε). Real orthonormal eigenvectors supply coefficients with unit total absolute weight. Cauchy–Schwarz bounds the sum of their squares below by the reciprocal dimension.

**Theorem 1.2 (Sharpness for distinct coordinate states).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.triangular_matrix_coefficient_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.triangular_matrix_coefficient_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every C < π² there is an even-dimensional real symmetric matrix with simple spectrum 0, …, 2m−1 and distinct departure and arrival coordinates. For the normalized real eigenvector products, their squared sum D is 1/(2m). At T = π the triangular mean M of the actual squared transition amplitude satisfies π²(D−M) > CD. Complete the constant and alternating unit rows to an orthogonal matrix and conjugate the diagonal of the spectrum. The squared residue weight and the modal triangular mean both scale by 1/(2m)².

**Theorem 1.3 (Central square-root-two weighted path).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.central_defect_triangular_average`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.central_defect_triangular_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fixed path with 2(n+1) sites and central square-root-two edge has actual positive spectral gap δ at least (2√2/(1+√2)²)/(n+1)³. For ε > 0 and T ≥ π/(δ√ε) the triangular mean of the squared modulus of the actual complex matrix exponential entry from the first to last site is at least (1−ε)/(2(n+1)).

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.central_defect_triangular_average`
- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.reflected_triangular_average`
- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow.triangular_matrix_coefficient_sharp`
- Dependency: [D5/S3/Quantum/Matrix/Jacobi/ReflectedSpectralWindow](ReflectedSpectralWindow.md)
- Dependency: [D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow](TriangularSpectralWindow.md)
