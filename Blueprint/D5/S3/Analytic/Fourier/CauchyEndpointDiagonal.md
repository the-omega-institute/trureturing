# Inward endpoint of the continued Cauchy diagonal integral

## Abstract

The exact inward endpoint expansion of the continued Cauchy diagonal integral.

**Theorem 1.1 (Logarithmic diagonal).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.continuedCauchy_diag_eq_log`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.continuedCauchy_diag_eq_log` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For u > 0 and 0 ≤ δ < N, put d = 2N. The diagonal at b = N − δ is log((d + u − δ)/(u + δ))/(d − 2δ). Partial fractions give a difference of logarithms with limit zero at infinity.

**Definition 1.2 (Diagonal integral).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral`

*Formalization.* `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar Lebesgue integral over 0 < u < m of the literal continued Cauchy kernel at (u,u) and b = N − δ.

**Theorem 1.3 (Exact antiderivative on the open window).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m > 0 and 0 ≤ δ < N, set d = 2N and F(t) = t log t − t, with F(0) = 0. The diagonal integral is [F(m+d−δ) − F(d−δ) − F(m+δ) + F(δ)]/(d−2δ). The endpoint δ = 0 uses the integral of log from zero.

**Theorem 1.4 (Endpoint moment).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For N,m > 0, put d = 2N. At δ = 0 the diagonal integral is I₀/d, where I₀ = m log(1+d/m) + d log(1+m/d).

**Theorem 1.5 (Logarithmic loss and finite coefficient).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_loss_isBigO`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_loss_isBigO` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For fixed N,m > 0 and d = 2N, subtract the diagonal integral at δ from its value at zero. As δ approaches zero through positive values, the loss equals δ log(N/δ)/d + δ[(1+log(m/N)+log(1+m/d))/d − 2I₀/d²] with remainder O(δ²(1+log(N/δ))). Two bounds for log give quadratic remainders for the terms with positive arguments at the endpoint. The exact denominator accounts for the correction involving I₀. This is the scalar diagonal integral of equation (11), §3. https://github.com/the-omega-institute/trureturing-books/issues/10383#issuecomment-7683110940

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.continuedCauchy_diag_eq_log`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_eq`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_loss_isBigO`
- Truth anchor: `D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.diagonalIntegral_zero`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCompoundMoment](CauchyCompoundMoment.md)
