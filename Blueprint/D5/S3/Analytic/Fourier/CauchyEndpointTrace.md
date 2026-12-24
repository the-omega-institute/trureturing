# Signed Cauchy window trace

## Abstract

The trace of the signed continued Cauchy window operator.

**Theorem 1.1 (Pointwise factorization on the closed shift interval).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointTrace.window_kernel_factorization`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointTrace.window_kernel_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix N,m > 0 and −N ≤ b ≤ N. The smaller denominator offset takes weight w^(1/4), and the larger takes w^(−1/4), for w > 0. The squared row masses admit integrable bounds of order w^(−1/2) near zero and w^(−3/2) at infinity. The reciprocal weights cancel pointwise. The resulting integral gives the literal zero-extended kernel, including at every diagonal point and at both signed endpoints.

**Theorem 1.2 (Mixed Gram operator and diagonal trace).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointTrace.window_operator_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointTrace.window_operator_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On complex Lebesgue L², the zero-extended integral kernel operator equals the adjoint of the left factor operator times the right factor operator. Both factors are Hilbert–Schmidt. Parseval and Fubini give the trace as the integral of the literal diagonal on the open window. For b = N−δ this scalar integral is diagonalIntegral, whose finite part is given by diagonalIntegral_loss_isBigO. https://github.com/the-omega-institute/trureturing-books/issues/10383#issuecomment-7683110940

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointTrace.window_kernel_factorization`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointTrace.window_operator_trace`
- Dependency: [D5/S3/Analytic/Fourier/CauchyEndpointDiagonal](CauchyEndpointDiagonal.md)
- Dependency: [D5/S3/Observer/HilbertGeometry/HilbertPathFundamentalTheorem](../../Observer/HilbertGeometry/HilbertPathFundamentalTheorem.md)
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition](../../Quantum/Analysis/NullConeGravity/IntegralKernel/Composition.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/GeneralProduct](../../Quantum/Analysis/TraceClass/GeneralProduct.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/Pairing](../../Quantum/Analysis/TraceClass/Pairing.md)
