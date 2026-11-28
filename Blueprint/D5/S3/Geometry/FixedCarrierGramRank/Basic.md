# Finite Gram matrices and the reflected Gram form

## Abstract

How does simultaneous translation determine the reflected four-point Gram form?

**Definition 1.1 (Cyclic and integer coordinates).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Basic.Carrier`

*Formalization.* `D5/S3/Geometry/FixedCarrierGramRank/Basic.Carrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The fixed carrier G is the additive group (ℤ/6ℤ) × ℤ, with addition in each coordinate. Its zero is (0, 0).

**Definition 1.2 (A uniform Gram-rank budget).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Basic.IsGramKernel`

*Formalization.* `D5/S3/Geometry/FixedCarrierGramRank/Basic.IsGramKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On a type with addition, a rational kernel K with natural-number budget r is symmetric, takes values in [0, 1], and has K(x, y) = 1 exactly when x = y. It is invariant under adding the same element on the right of both arguments. For every finite tuple p, the real matrix with entries K(pᵢ, pⱼ) is positive semidefinite and has rank at most r. The same r applies to every tuple, including empty tuples and tuples with repeated points.

**Definition 1.3 (A kernel attaining zero).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Basic.IsGramKernelWithZero`

*Formalization.* `D5/S3/Geometry/FixedCarrierGramRank/Basic.IsGramKernelWithZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A Gram kernel with budget r attains zero when some pair x, y has K(x, y) = 0.

**Definition 1.4 (The sampled Gram form).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Basic.gramQuadratic`

*Formalization.* `D5/S3/Geometry/FixedCarrierGramRank/Basic.gramQuadratic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite tuple p and coefficients a in the scalar type of K, the form is the sum over i of aᵢ times the sum over j of K(pᵢ, pⱼ) aⱼ. The scalar operations used are commutative addition with zero and multiplication.

**Theorem 1.5 (The four-point reflected Gram form).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Basic.reflected_gram_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Basic.reflected_gram_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let K take values in a commutative ring and be invariant under adding the same element to both arguments in an additive commutative group. Every diagonal entry equals d = K(0, 0). Set s = g − h − h. On the tuple (0, g, h, g − h) with coefficients (1, −1, −c, c), the form equals 2d − (K(0, g) + K(g, 0)) − 2c((K(0, h) − K(g, h)) + (K(h, 0) − K(h, g))) + c²(2d − (K(0, s) + K(s, 0))).

For a symmetric rational kernel with K(0, 0) = 1 this becomes 2(1 − K(0, g)) − 4c(K(0, h) − K(g, h)) + 2c²(1 − K(0, s)).

## References

- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Basic.Carrier`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Basic.IsGramKernel`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Basic.IsGramKernelWithZero`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Basic.gramQuadratic`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Basic.reflected_gram_quadratic`
