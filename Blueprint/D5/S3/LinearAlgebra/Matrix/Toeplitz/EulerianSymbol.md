# The damped Eulerian symbol

## Abstract

The damped Eulerian symbol.

**Theorem 1.1 (The damped Eulerian symbol).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol.rationalToeplitz_eq_dampedMatrix`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol.rationalToeplitz_eq_dampedMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max A. Alekseyev, Dmitry I. Khomovsky (2026). *Dodgson Condensation and Vaporisation: Recurrences for Structured Determinants*. DOI: [10.48550/arXiv.2611.40011](https://doi.org/10.48550/arXiv.2611.40011). URL: <https://arxiv.org/abs/2611.40011v1>.

*Commentary.*

The Eulerian power-generating series identifies each rational-symbol coefficient. In position (i,j), a nonzero signed distance contributes the corresponding power of its absolute value times the same power of the damping parameter. The zero distance gives the separate diagonal parameter.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol.rationalToeplitz_eq_dampedMatrix`
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/CoefficientAlgebra](CoefficientAlgebra.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/DayFormula](DayFormula.md)
