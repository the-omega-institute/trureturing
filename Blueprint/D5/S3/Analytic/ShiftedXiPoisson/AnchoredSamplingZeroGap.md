# Limits of the minimizing ratios and the sharp coefficient

## Abstract

Exact small-scale limits for the anchored quadratic cost gap

**Theorem 1.1 (The normalized gap coefficient tends to 81/2 + 27√3).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap.optimizer_limits_at_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap.optimizer_limits_at_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three anchored readings with a common absolute error bound and multiplicity cap three, let the scale approach zero from above. The optimal inner ratio tends to 2/3. The minimizing ratio of the extended quadratic gap quotient tends to 1/√3. Evaluating the quotient at those moving minimizers gives the limit 81/2 + 27√3.

The limiting normalized cost at ratio r is 2/(r²(1−r)). Clearing the positive denominator exposes a squared factor in the difference from its minimum. The limiting quotient off the diagonal admits a second squared-factor identity at 1/√3. At positive scales, convexity confines each minimizing ratio between any two nearby test points whose cost is higher than at the limiting ratio. Continuity transfers these strict comparisons to all sufficiently small scales. The quotient test points lie below 2/3, and the two limiting ratios are separated, so the ordinary quotient formula gives the value limit.

The endpoint expression is an analytic extension of the normalized cost. The inverse-sampling model uses only positive scales.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap.optimizer_limits_at_zero`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient](AnchoredSamplingEndpointQuotient.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness](AnchoredSamplingUniqueness.md)
