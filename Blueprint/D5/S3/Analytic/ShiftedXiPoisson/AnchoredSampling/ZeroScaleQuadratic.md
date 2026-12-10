# The second-order coefficient of the gap at zero scale

## Abstract

Second-order scale expansion of the sharp normalized gap

**Theorem 1.1 (The attained gap coefficient has an exact second-order term).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleQuadratic.gap_coefficient_right_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleQuadratic.gap_coefficient_right_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix three anchored readings with a common absolute error bound and multiplicity cap three. At each scale 0 < t ≤ 1, take any cost minimizer a(t) on (0,1) and any minimizer b(t) of the extended quadratic gap quotient about a(t) on the same interval. Write k(t) for the quotient evaluated at b(t). Set k₀ = 81/2 + 27√3 and L = −39/8 − (17/4)√3. As t tends to zero from above, (k(t) − k₀ − Lt)/t² tends to −1373/1152 − (101/144)√3.

The limiting ratios 2/3 and 1/√3 are distinct. At sufficiently small positive scales, expand the original quotient off the diagonal using the cost minimizer's second-order displacement and the quotient minimizer's first-order displacement. Rationalize the scale change of the square root before dividing by the scale. The remaining factors have continuous limits and the squared denominator tends to (1/√3 − 2/3)², which is positive.

The expansion concerns the approach to the analytic endpoint. The inverse sampling model uses positive scales.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleQuadratic.gap_coefficient_right_quadratic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope](QuotientMinimizerSlope.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope](ZeroScaleSlope.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic](../AnchoredSamplingQuadratic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap](../AnchoredSamplingZeroGap.md)
