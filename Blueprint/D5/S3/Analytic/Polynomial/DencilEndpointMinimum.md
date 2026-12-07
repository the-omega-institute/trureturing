# Dencil's sign polynomial

## Abstract

The sign polynomial and its degree-three and parameter-two cases.

For the terminating hypergeometric polynomial with parameters −α, −n, and 1−α−n, write cⱼ for its coefficient of degree j. The signed lag βₖ is the negative sum of cⱼcⱼ₊ₖ over 1 ≤ j ≤ n−k. The sign polynomial Q(α,n) is the sum of kβₖUₖ₋₁ over 1 ≤ k < n, where U is the second-kind Chebyshev polynomial. This is the sign convention in Sections 19 and 24 of arXiv:2612.04540v1.

**Theorem 1.1 (Exact difference in degree three).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.cubic_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.cubic_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For α > 1 and every real x, Q(α,3)(x) − Q(α,3)(−1) equals 12α(α−1)(2−α)(x+1)/((α+1)(α+2)²). Only the second lag contributes to the difference because the first multiplies a constant.

**Theorem 1.2 (Degree-three endpoint minimum).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.cubic_endpoint_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.cubic_endpoint_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1 < α ≤ 2 and x ≥ −1, the factors in the degree-three formula give Q(α,3)(−1) ≤ Q(α,3)(x).

**Theorem 1.3 (The sign polynomial at parameter two).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.Q_param_two`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.Q_param_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 2, Q(2,n) is the constant polynomial with value 2n(n−1)/(n+1)². The coefficients above degree two vanish, so only the first lag survives.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.Q_param_two`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.cubic_difference`
- Truth anchor: `D5/S3/Analytic/Polynomial/DencilEndpointMinimum.cubic_endpoint_minimum`
