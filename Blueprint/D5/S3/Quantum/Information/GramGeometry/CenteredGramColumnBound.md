# Centered Hermitian Gram mass from one column

## Abstract

A distinguished column bounds the squared centered Frobenius norm of a Hermitian matrix.

**Theorem 1.1 (Diagonal contrast and first-column mass).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/CenteredGramColumnBound.centered_first_column_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/CenteredGramColumnBound.centered_first_column_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a Hermitian matrix of size n+1, with n positive, and let m be its mean real diagonal entry. The centered squared Frobenius norm bounds the first centered diagonal square times 1+1/n plus twice the squared off-diagonal norm of the first column. Cauchy–Schwarz accounts for the remaining n diagonal entries. Hermiticity gives equal mass in the first column and first row.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/CenteredGramColumnBound.centered_first_column_bound`
