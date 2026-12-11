# Integrality of matrix eigenvalues and rational ratios

## Abstract

Integer matrices give algebraically integral eigenvalues, and integral ratios of integers give divisibility.

**Theorem 1.1 (Eigenvalues of an integer matrix are integral over the integers).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.integral_spectrum_integer_matrix`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.integral_spectrum_integer_matrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C be an integer square matrix on a finite index type with decidable equality. For a field K, cast each entry of C to K using the canonical integer ring homomorphism. Each element of the spectrum of the resulting matrix is integral over the integers.

A spectral value is a root of the characteristic polynomial over K. The characteristic polynomial commutes with the entrywise cast, so the monic integer characteristic polynomial of C witnesses integrality.

**Theorem 1.2 (An integral ratio gives integer divisibility).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.rational_divisibility`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.rational_divisibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let x and y be integers with y nonzero, and let K be a field of characteristic zero. If the quotient of their casts to K is integral over the integers, then y divides x in the integers.

The quotient is the cast of the rational number x divided by y. Integrality descends along this cast, and the integers are integrally closed in the rationals. Writing the quotient as an integer and clearing the nonzero denominator gives the divisibility witness.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.integral_spectrum_integer_matrix`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.rational_divisibility`
