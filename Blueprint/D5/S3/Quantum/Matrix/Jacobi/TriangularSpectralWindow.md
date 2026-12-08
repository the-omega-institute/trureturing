# Sharp triangular spectral window

## Abstract

Sharp triangular spectral window

**Definition 1.1 (Triangular time average).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangularMean`

*Formalization.* `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangularMean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integrate a real energy function on [0,T] against 2(T−t)/T². For T > 0 this is the triangular probability density.

**Theorem 1.2 (Relative error at separated frequencies).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangular_relative_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangular_relative_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite real frequencies pairwise separated by δ > 0, real coefficients c, and T > 0, the triangular mean of ∑ᵢⱼ cᵢcⱼ cos((λᵢ−λⱼ)t) differs from D = ∑ cᵢ² in absolute value by at most π²D/(δT)². The cosine response at nonzero frequency ω is 2(1−cos(ωT))/(ωT)², and the zero-frequency response is 1. Order the spectrum and apply the inverse-square width to the real and imaginary phase components.

**Theorem 1.3 (Optimality of π²).**

Lean statement: `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangular_coefficient_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangular_coefficient_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every C < π², some even dimension 2m with frequencies λᵢ = i, alternating coefficients cᵢ = (−1)ⁱ and T = π satisfies C times the diagonal weight strictly less than π² times the diagonal weight minus the triangular mean. Count both directions of odd index differences, use a finite partial sum of odd reciprocal squares exceeding C/8, and choose the dimension so that the boundary loss is sufficiently small.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangularMean`
- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangular_coefficient_sharp`
- Truth anchor: `D5/S3/Quantum/Matrix/Jacobi/TriangularSpectralWindow.triangular_relative_error`
- Dependency: [D5/S3/Quantum/Matrix/Jacobi/SeparatedInverseSquareKernel](SeparatedInverseSquareKernel.md)
