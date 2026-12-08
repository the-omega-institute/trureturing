# The attained quadratic-gap coefficient has negative second derivative throughout the interior scale interval

## Abstract

Negative scale curvature of the attained gap

**Theorem 1.1 (Uniform negative bound on the ordinary second derivative).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature.attained_gap_deriv2_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature.attained_gap_deriv2_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the three anchored readings model with a common absolute error bound and multiplicity cap three, fix a scale strictly between zero and one. Throughout a neighborhood of that scale, let the anchor minimize the normalized cost and let the test ratio minimize the extended quadratic-gap quotient about that anchor. Both minimizations range over ratios strictly between zero and one. The attained sharp normalized quadratic-gap coefficient has ordinary second derivative at most minus one billionth at the chosen scale.

Hold the quotient ratio fixed at its minimizing value at the base scale and let the cost anchor move with scale. The fixed-ratio quotient touches the attained coefficient from above. The analytic paths give second differentiability, so the second derivative of the attained coefficient is at most that of the fixed-ratio quotient at contact.

Stationarity cancels the first-order anchor term in the numerator derivative. Differentiating the stationary identity and the moving denominator gives the factored curvature numerator. The numerator is the fixed-ratio second derivative times the square of the separation. Since the separation is strictly between zero and one, the negative bound on the numerator also bounds the fixed-ratio second derivative from above.

The existing optimizer brackets enclose the actual ratios in one of 562 rational root boxes. Closed subdivisions of these boxes have 1,588 leaves. Outward-rounded bounds give an upper endpoint at most minus one billionth on every leaf, including the shared endpoints. A positive rational cutoff supplies the optimizer brackets in the cell adjoining zero.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature.attained_gap_deriv2_neg`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapDerivative](NegativeGapDerivative.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/PositiveScaleAnalytic](PositiveScaleAnalytic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison](../AnchoredSamplingIntermediateGapComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison](../AnchoredSamplingLowGapComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison](../AnchoredSamplingWideGapComparison.md)
