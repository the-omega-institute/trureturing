# Nonobtuse ternary Gram comparison

## Abstract

A nonobtuse unit-diagonal ternary Gram matrix has a sharp determinant bound from a Rayleigh cap.

**Theorem 1.1 (Sharp quadratic upper bound).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_le_of_rayleigh`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_le_of_rayleigh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A Rayleigh test on a nonzero vector supplies an eigenvalue s at most the cap E. Positivity of the Gram matrix gives s nonnegative, and the unit diagonal gives the sum of eigenvalues equal to three.

The determinant of the identity minus the Gram matrix is minus twice the product of its three pairings. Its nonpositive sign implies that the other two eigenvalues have product at most 2 minus s. Multiplication by s and monotonicity on the interval from zero to one give the stated comparison.

Equality holds for the unit-diagonal Gram with only one nonzero pairing, equal to 1 minus E. This supplies a geometric upper bound on the same determinant used in the integral shell comparison.

**Theorem 1.2 (Strict comparison for acute full-rank triples).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_lt_of_rayleigh`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_lt_of_rayleigh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive definiteness makes the selected eigenvalue strictly positive. Strictly positive pairings make the determinant of identity minus Gram strictly negative. The product comparison is then strict, so the geometric determinant bound is strict as well.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_le_of_rayleigh`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/NonobtuseTernaryGram.det_lt_of_rayleigh`
