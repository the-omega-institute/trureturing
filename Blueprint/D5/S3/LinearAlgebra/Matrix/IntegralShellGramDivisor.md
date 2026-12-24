# Integral shell Gram divisor

## Abstract

A common maximal-minor divisor gives an arithmetic lower bound for the integral Gram determinant.

**Theorem 1.1 (Square divisibility and the nonzero Gram lower bound).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/IntegralShellGramDivisor.gram_divisor_and_size`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/IntegralShellGramDivisor.gram_divisor_and_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cauchy–Binet expands the integer Gram determinant into the sum of the squares of all maximal row minors. A common integer divisor d of the minors therefore gives a divisor d² of the determinant.

If at least one minor is nonzero, write that minor as d times a nonzero integer. The integer quotient has square at least one. Its corresponding nonnegative summand is at least d² and bounds the entire sum below.

This supplies the arithmetic side of the common-determinant comparison for normalized integral ray shells, before the geometric spectral estimate is applied.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/IntegralShellGramDivisor.gram_divisor_and_size`
- Dependency: [D5/S3/Quantum/Schatten/CompoundMatrices](../../Quantum/Schatten/CompoundMatrices.md)
