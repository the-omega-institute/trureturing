# The optimal coefficient has strictly negative derivative at each interior scale

## Abstract

Negative derivative of the attained gap

**Theorem 1.1 (The sharp normalized quadratic gap has negative scale derivative).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative.attained_gap_deriv_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative.attained_gap_deriv_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the three-reading model with a common absolute error bound and multiplicity cap three, fix a scale strictly between zero and one. Suppose the cost anchor and quotient ratio select their respective interior minima throughout a neighborhood of that scale. The resulting attained coefficient has strictly negative derivative there.

At any interior base scale, hold the quotient ratio at its minimizing value there and let the cost anchor continue to vary. The resulting quotient agrees with the attained coefficient at the base scale and bounds it from above nearby. Both functions are differentiable by the analytic optimizer paths and separation of the ratios. Their difference has a local minimum at the contact point, so their derivatives agree.

The minimizing ratios lie in the brackets of a certified rational scale interval. The derivative with the quotient ratio held fixed is strictly negative within that interval. Every interval used has distinct endpoints, which identify its within-interval derivative with the ordinary derivative even at a junction. For the interval adjoining zero, a positive rational lower bound below the base scale keeps the certificate in the admissible range.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative.attained_gap_deriv_neg`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleAnalytic](PositiveScaleAnalytic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison](../AnchoredSamplingIntermediateGapComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison](../AnchoredSamplingLowGapComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison](../AnchoredSamplingWideGapComparison.md)
