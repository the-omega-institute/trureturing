# Exact four-dimensional Hermitian positivity from the shifted determinant

## Abstract

Exact four-dimensional Hermitian positivity from the shifted determinant

**Theorem 1.1 (A literal four-dimensional operator is PSD exactly when its real shifted determinant has nonnegative coefficients).**

Lean statement: `D5/S3/Quantum/FourierCircuit/HermitianQuarticPositive.positive_iff_quartic_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/HermitianQuarticPositive.positive_iff_quartic_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The theorem consumes the determinant of the original Hermitian operator rather than a supplied eigenvalue factorization. The real factors follow by evaluating its characteristic polynomial at the negative shift; dimension four cancels the sign. Nonnegative spectral values give nonnegative elementary symmetric coefficients, and a negative spectral value would create a positive root that the coefficient conditions exclude. This separates operator positivity from any Pauli-axis or eigenframe selection, and does not settle unrestricted dimension-six mutually unbiased bases.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/HermitianQuarticPositive.positive_iff_quartic_coefficients`
