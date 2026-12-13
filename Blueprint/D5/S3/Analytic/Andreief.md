# Integrating a product of determinants

## Abstract

Andréief's identity for two finite evaluation determinants.

**Theorem 1.1 (Andréief's identity).**

Lean statement: `D5/S3/Analytic/Andreief.integral_det_mul_det`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Andreief.integral_det_mul_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrate the product of two evaluation determinants against a finite product of copies of the same sigma-finite measure. If all mixed products of the scalar functions are integrable, the result is the determinant of their pairwise integrals times the factorial of the dimension. Expand both determinants, integrate each product of coordinate functions, and use column permutation of the mixed pairing matrix to sum the two signs.

## References

- Truth anchor: `D5/S3/Analytic/Andreief.integral_det_mul_det`
