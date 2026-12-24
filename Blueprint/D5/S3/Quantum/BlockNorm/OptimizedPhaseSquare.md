# Optimized phase-square bound

## Abstract

The full complex phase circle controls the second harmonic in the evaluated weighted square.

**Theorem 1.1 (Optimize the phase of the evaluated square).**

Lean statement: `D5/S3/Quantum/BlockNorm/OptimizedPhaseSquare.evaluated_phase_square_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/BlockNorm/OptimizedPhaseSquare.evaluated_phase_square_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K be positive definite. Suppose K plus z L plus the conjugate of z times the adjoint of L is positive semidefinite for every unit complex phase z. For any test vector x, its real quadratic evaluation on K bounds the real sum of the two directed weighted energies plus twice the modulus of its evaluation on L K-inverse L. The Schur complement for opposite phases yields a square bound. A unit complex phase aligns the second-harmonic coefficient with the nonnegative real axis.

## References

- Truth anchor: `D5/S3/Quantum/BlockNorm/OptimizedPhaseSquare.evaluated_phase_square_bound`
