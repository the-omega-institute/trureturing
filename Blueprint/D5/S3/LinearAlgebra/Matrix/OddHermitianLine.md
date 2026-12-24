# Hermitian collinearity in odd dimension

## Abstract

An odd matrix size constrains normalized families with scalar difference Gram matrices.

**Theorem 1.1 (Collinearity from scalar anticommutators).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OddHermitianLine.hermitian_collinear_of_odd_scalar_sq`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OddHermitianLine.hermitian_collinear_of_odd_scalar_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X and Y be Hermitian complex matrices of odd size. Assume that X squared is t times the identity with t real and nonzero, that Y squared is a real scalar matrix, and that their anticommutator is b times the identity with b real. Then Y is b divided by twice t times X.

Subtract this multiple of X from Y. The residual anticommutes with the invertible matrix X. The determinant in odd dimension makes the residual singular, and its Hermitian symmetry and scalar square force it to vanish.

**Theorem 1.2 (A common Hermitian direction for a normalized family).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/OddHermitianLine.normalized_differences_lie_in_hermitian_span`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/OddHermitianLine.normalized_differences_lie_in_hermitian_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take an odd-size complex matrix family containing zero and identity. Assume the conjugate transpose of every difference times that difference is a real scalar times identity. Every matrix in the family lies in the complex span of the identity and a single Hermitian matrix with real scalar square.

The norm-square formulas relative to zero and identity determine the real parts. The differences of the remaining Hermitian parts have scalar squares, so polarization gives scalar anticommutators.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OddHermitianLine.hermitian_collinear_of_odd_scalar_sq`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/OddHermitianLine.normalized_differences_lie_in_hermitian_span`
