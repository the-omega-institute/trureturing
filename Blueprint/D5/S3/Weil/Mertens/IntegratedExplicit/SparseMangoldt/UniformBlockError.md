# Uniform Block Error for Sparse Mangoldt Samples

## Abstract

The rounded and truncated observations give a normalized quadrature error bounded uniformly on every norm ball of Mellin exponents.

**Definition 1.1 (Constant for a norm ball).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError.uniformBlockConstant`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError.uniformBlockConstant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real radius A, the constant K(A) is 1306 exp((A+1)(log(5/2)+π)) + 725·2^(A+1).

**Theorem 1.2 (Uniform error for the actual finite observations).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError.sparse_mangoldt_uniform_block_error`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError.sparse_mangoldt_uniform_block_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer j ≥ 1 and exponent s of norm at most A, the difference between the weighted sample sum and the integral of the normalized block integrand over [1,2] has norm at most K(A)(j+1). Both integrands use the Mellin factor t^(−s−1). The sample integrand uses the half-up rounded denominator and the cutoff 2·2ʲ(j+1)².

Put N = 2ʲ. The closed disk of radius 1/2 about each point of [1,2] lies inside the unit disk about 3/2. Cauchy's estimate bounds the derivative of the centered holomorphic sum there by 1306N(j+1). The rounded argument divided by N stays in [1,2] and moves by at most 1/(2N). The real segment derivative bound therefore gives a rounding error of at most 653(j+1). Truncation adds at most 72(j+1), and the Mellin factor on [1,2] has norm at most 2^(A+1).

The degree-j polynomial approximation contributes at most 653N(j+1) exp((A+1)(log(5/2)+π))·2^(−j). Positive Fejér exactness counts this bound once in the integral and once in the weighted sum, then adds the sample perturbation. https://github.com/the-omega-institute/trureturing/issues/36755 https://github.com/the-omega-institute/trureturing-requests/issues/961

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError.sparse_mangoldt_uniform_block_error`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/UniformBlockError.uniformBlockConstant`
- Dependency: [D5/S3/Analytic/CauchyPolynomialApproximation](../../../../Analytic/CauchyPolynomialApproximation.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/HolomorphicBlock](HolomorphicBlock.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldt/Rounding](Rounding.md)
