# Bounded Schur energy and attainment

## Abstract

Two operator ranges determine the lower-bound and attainment conditions for Schur energy.

**Theorem 1.1 (Actual ranges for the two variational conditions).**

Lean statement: `D5/S3/HilbertOperators/SchurQuadraticRange.bounded_and_attained_iff`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/SchurQuadraticRange.bounded_and_attained_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let E and F be complete inner-product spaces over an RCLike scalar field, T a bounded linear map from E to F, and b a vector of E. For x in E, set q(x) equal to the squared norm of Tx minus twice the real part of the inner product of b with x. The range of q is bounded below exactly when b belongs to the actual range of the adjoint T*. The function attains a global minimum exactly when b belongs to the actual range of T*T.

A lower bound controls the real quadratic on each line. Its nonpositive discriminant bounds the real part of the linear term. Phase rotation gives the scalar modulus bound by a constant times the norm of Tx. The bounded functional extends to the closure of the range of T, and Riesz representation provides an adjoint preimage of b.

With b = T*y, the energy is the squared residual norm minus the squared norm of y. The normal equation characterizes attainment. In the positive-operator formulation take T to be the positive square root of the internal block C. The resulting ranges are those of the square root and of C, respectively. The theorem supports infinite-dimensional blocks with nonclosed range.

## References

- Truth anchor: `D5/S3/HilbertOperators/SchurQuadraticRange.bounded_and_attained_iff`
