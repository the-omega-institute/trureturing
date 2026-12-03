# A fixed upper block at an early threshold

## Abstract

Sign of the quadratic correction at early Nyman thresholds

**Theorem 1.1 (The residual derivative two orders above the threshold is positive).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign.early_threshold_derivative_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign.early_threshold_derivative_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix an interior depth z in (0, 1/2] and a finite upper block B in (z, 1]. Let g be the kernel residual after subtracting the interpolant on B and dividing by the monic node polynomial Q. If |B| + k is even and the k-th derivative of g vanishes at z, then its (k + 2)-nd derivative is positive. When k ≥ 1, the coalescence law gives a negative quadratic correction, since the intervening odd derivative is strictly negative.

The kernel is 4/x² − 2/x minus the inverse square of 1 + √(1 − x). The square-root term has a positive integral over u > 0 with spectral parameter s = 1 + u² and factor (s − x)⁻¹. In the residual for the fixed block, the error of interpolating this factor is Q(x)/(Q(s)(s − x)). The integral formula at depth one follows by dominated convergence. When 1 belongs to B, its factor in Q(s) cancels u² in the integral density. All other upper-node denominators have positive uniform lower bounds.

Normalize derivatives by the order factorial. At even total order the rational pole term is a positive product P times 4S − 2, where S is the sum of the reciprocal nodes with z counted k + 1 times. The zero derivative equates this term with the positive integral at the same order. Raising the order by two multiplies the integral pointwise by (s − z)⁻² ≤ z⁻². The pole term gains the same factor z⁻² and a strictly positive surplus 8P/z³, so the new difference is positive.

The bound 1/2 is sharp as a uniform depth bound. For the empty upper block, the positive even thresholds decrease to 1/2 from above. The zero of the derivative two orders higher is strictly to the left, and that derivative is strictly decreasing at interior depths. At these thresholds the quadratic correction therefore has the opposite sign.

**Theorem 1.2 (A two-node upper block realizes an early threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign.endpoint_block_has_early_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign.endpoint_block_has_early_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

For every 0 < ε ≤ 1/2048, the upper block {1, 1 − ε²} has a threshold z in (ε, 1/2) at order two.

The fixed-block integrand at order two is 1/[(1 + u²)²(u² + ε²)(1 + u² − x)³]. At x = 1/2, integration on 0 < u < ε alone bounds the scaled integral below by 1/(4ε), which exceeds the rational pole part. At x = ε, the whole integral is at most 16/ε², and the rational part is at least 10/ε⁴. The two strict signs and continuity of the second derivative give an interior zero.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign.early_threshold_derivative_pos`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanEarlyThresholdSign.endpoint_block_has_early_threshold`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic](NymanOddGridAsymptotic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridMonotone](NymanOddGridMonotone.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock](NymanPrescribedUpperBlock.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanQuadraticCorrection](NymanQuadraticCorrection.md)
