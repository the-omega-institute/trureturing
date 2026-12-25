# Marked cyclotomic norm polynomial kernels

## Abstract

Marked cyclotomic norm polynomial kernels

**Theorem 1.1 (The actual consecutive cyclic norm-polynomial kernels compose exactly).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel.norm_polynomial_composite_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel.norm_polynomial_composite_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supplied additive norms intertwine the rotation action, the first is surjective, and each kernel is the image of its actual finite norm polynomial. The composite has exactly the shorter norm-polynomial image, derived by exact factorization of the longer polynomial rather than a scalar power-kernel assumption.

**Theorem 1.2 (A fixed marked image of an orbit generator gives the full cyclic norm kernel and its relative exponent).**

Lean statement: `D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel.marked_norm_polynomial_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel.marked_norm_polynomial_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the preceding actual composite kernel theorem. A fixed mark is the shorter norm-polynomial image of a generator of the existing orbit-word class model. Every element of that norm image is an integer multiple of the mark, and the higher absolute norm-polynomial vanishing gives annihilation by the relative degree on the full fixed kernel. No source-group annihilation by the genus degree or shallow rank assumption is imposed. The actual golden-unit depth, cyclic class module and number-field norm attachment are established by the separate written proof; primitive DVR blocks and integral-unit quotient classifications remain written conclusions.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel.marked_norm_polynomial_kernel`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/MarkedNormPolynomialKernel.norm_polynomial_composite_kernel`
- Dependency: [D5/S3/Arith/CyclotomicFields/OrdinaryGoldenGenus](OrdinaryGoldenGenus.md)
