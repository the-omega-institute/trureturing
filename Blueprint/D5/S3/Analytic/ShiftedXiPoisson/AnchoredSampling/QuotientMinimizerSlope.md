# The right slope of the quotient-minimizing ratio

## Abstract

First-order motion of the quotient minimizer at zero scale

**Theorem 1.1 (The quotient-minimizing ratio moves with right slope (2√3−3)/81).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope.quotient_minimizer_right_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope.quotient_minimizer_right_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix three anchored readings with a common absolute error bound and multiplicity cap three. At each scale 0 < t ≤ 1, let a(t) be any minimizer of the normalized cost on (0,1). Let b(t) be any minimizer on that interval of its extended quadratic gap quotient about a(t). As t tends to zero from above, (b(t) − 1/√3)/t tends to (2√3−3)/81.

The two limiting ratios are separated, so the quotient stationarity equation uses its off-diagonal form at all sufficiently small positive scales. Its endpoint numerator factors as the difference from 1/√3 times a factor that has a nonzero limit there. Rationalizing the difference of radial cost derivatives and using the known slope of a(t) gives the limit of the remaining perturbation after division by t. Dividing the stationary identity by the endpoint factor gives the stated slope.

The inverse sampling design uses positive scales. The limiting ratio and derivative describe the approach to the analytic endpoint.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/QuotientMinimizerSlope.quotient_minimizer_right_slope`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/ZeroScaleSlope](ZeroScaleSlope.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate](../AnchoredSamplingNearUnitCertificate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths](../AnchoredSamplingOptimizerPaths.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap](../AnchoredSamplingZeroGap.md)
