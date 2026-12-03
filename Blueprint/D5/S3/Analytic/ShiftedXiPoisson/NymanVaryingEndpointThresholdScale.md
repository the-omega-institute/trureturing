# The three-node threshold with varying rates of approach

## Abstract

Nyman thresholds with independently varying depth gaps

**Theorem 1.1 (A unique threshold below the moving upper block).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale.eventually_unique_varying_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale.eventually_unique_varying_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Let q tend to zero as ε tends to zero through positive values. Assume 0 < p(ε) < q(ε) for all sufficiently small ε, so p also tends to zero. Fix an odd natural order k. The k-th derivative of the residual for upper depths {1, 1 − p(ε)², 1 − q(ε)²} eventually has exactly one zero in (0, 1 − q(ε)²). The derivative is positive at p(ε)q(ε) and negative at every fixed depth in (0, 1/2) for sufficiently small ε. The existing strict decrease gives uniqueness.

**Theorem 1.2 (The scale is set by the product of the two gaps and their sum).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale.varying_threshold_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale.varying_threshold_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Under the same assumptions on p, q, and k, let z(ε) be any eventual family of derivative zeros in (0, 1 − q(ε)²). Then z(ε)^(k+2)/[p(ε)q(ε)(p(ε)+q(ε))] tends to 2(k+1). The ratio p(ε)/q(ε) may vary throughout (0, 1).

Use the three-node pole and resolvent identity, with the derivative divided by k!. Substitute u = pv and set r = p/q. Multiplying the half-line integral by pq(p+q) leaves a shape factor (1+r)/[(1+v²)(1+r²v²)] with integral π/2. For depths z ≤ 1/2, the difference of the smooth factor from (1−z)^−(k+1) is bounded by 2^(k+2)(k+2)(pv)²/(1+(pv)²). Multiplying by the shape factor bounds the integrated difference by π·2^(k+2)(k+2)p, uniformly over 0 < r < 1.

The sign at each fixed small depth and strict decrease force the root to tend to zero. At the root, multiplying the pole term by z^(k+2) gives limit 4(k+1). The normalized integral, including 4/π, tends to 2. The equality of the two contributions gives the normalized limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale.eventually_unique_varying_threshold`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale.varying_threshold_scale`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale](NymanThreeEndpointThresholdScale.md)
