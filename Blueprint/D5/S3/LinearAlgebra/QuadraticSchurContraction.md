# Quadratic Schur contraction

## Abstract

A singular quadratic block pencil forces a singular second-order Schur complement.

**Theorem 1.1 (Second-order singularity on the critical block).**

Lean statement: `D5/S3/LinearAlgebra/QuadraticSchurContraction.quadratic_schur_det_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/QuadraticSchurContraction.quadratic_schur_det_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the upper left block be t squared times F, and the off-diagonal blocks start at order t with B and C. Suppose the lower right block has invertible constant term D and all blocks are quadratic in t. If the full matrix is singular on a positive interval abutting zero, then the Schur complement of D with blocks F, B and C is singular. The proof rescales the two critical-block coordinates by t, uses the determinant polynomial on the interval, and evaluates that polynomial at zero. This applies to degeneracy of the critical eigenspace without selecting an eigenvector that varies continuously with t.

## References

- Truth anchor: `D5/S3/LinearAlgebra/QuadraticSchurContraction.quadratic_schur_det_eq_zero`
