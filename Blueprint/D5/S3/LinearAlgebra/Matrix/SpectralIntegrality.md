# Integrality of matrix eigenvalues and rational ratios

## Abstract

Spectral integrality and prime-power divisibility for integer matrix powers.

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

**Theorem 1.3 (Divisibility of matrix powers forces spectral divisibility).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.spectrum_divisible_of_pow_entries`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.spectrum_divisible_of_pow_entries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a square integer matrix on a nonempty finite index type. Suppose its spectrum over an algebraically closed field of characteristic zero consists of integer casts. For a prime p and natural numbers r, m and k with m(r − 1) < k, assume every entry of A to the m is divisible by p to the k. Then each integer eigenvalue is divisible by p to the r.

The entrywise quotients form an integer matrix. The m-th power of an original eigenvalue divided by p to the k is an eigenvalue of that matrix. Its integrality gives integer divisibility, and the strict exponent bound forces the valuation of each nonzero eigenvalue to be at least r.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.integral_spectrum_integer_matrix`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.rational_divisibility`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SpectralIntegrality.spectrum_divisible_of_pow_entries`
