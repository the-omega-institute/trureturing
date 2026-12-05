# Rate of approach to the simplex endpoint

## Abstract

A uniform upper bound on the difference between the scaled tetrahedral average and its triangular endpoint.

**Theorem 1.1 (Inverse-linear endpoint error).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate.tetrahedronAverage_endpoint_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate.tetrahedronAverage_endpoint_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix real face exponents α, β and γ. Write T₃(η) for the triangle probability average of exp(αx₁ + βx₂ + ηx₃). Write T₄(δ) for the tetrahedral probability average of exp(αx₁ + βx₂ + γx₃ + δx₄). The nonnegative coordinates sum to one in both averages. The probability normalization is twice the coordinate integral on the triangle and six times the coordinate integral on the tetrahedron.

One constant C ≥ 0 bounds |λ T₄(−λ)/3 − T₃(γ)| by C/(1 + λ) for every real λ ≥ 0. The proof gives the choice C = 4 exp(|α| + |β|) + 2 |γ| exp(|α| + |β| + |γ|).

The multiplicative simplex identity writes the signed discrepancy as −T₃(−λ) − γ T₄(−λ)/3, including λ + γ = 0. Slicing either integral in its slack coordinate reduces the bound to an exponential integral over an interval of length at most one. Its integral is at most 2/(1 + λ). The other exponents are bounded on the corresponding simplices by their absolute-value sums.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate.tetrahedronAverage_endpoint_rate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail](NymanFiniteScaleTail.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpoint](NymanSimplexEndpoint.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting](NymanThreeGapSplitting.md)
- Dependency: [D5/S3/Quantum/Measurement/ConditionalSubentropyGuessingBound](../../Quantum/Measurement/ConditionalSubentropyGuessingBound.md)
