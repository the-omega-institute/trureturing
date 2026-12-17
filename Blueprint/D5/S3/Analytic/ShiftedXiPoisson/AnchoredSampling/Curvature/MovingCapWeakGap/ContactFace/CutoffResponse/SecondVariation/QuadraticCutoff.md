# The quadratic signed cutoff volume

## Abstract

The quadratic signed cutoff volume

**Theorem 1.1 (Uniform quadratic expansion on a fixed contact ray).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the radial numerator vanishes at ρ. Fix a slope λ, set w=k+λt and d=w−W(t), and take small t>0 with d>0. The two strict gates at cutoff Q+t²E(m)+t⁴d²ℓ have symmetric-difference volume V(ℓ). The ratio V(ℓ)/(td³) is C₀+(Aₜ+λA_w)t+(B₀(λ)+16k√a ℓ/(G√H))t²+o(t²). For every fixed bounded interval of ℓ, the remainder is uniform over that interval, all references attaining Q, and all their minima m on the common face interval [k−R,k+R]. For each attaining reference, that minimum exists in the interior and is unique.

At the stationary face, the nonzero second derivative in the minimized coordinate gives a continuously differentiable minimizing branch and a twice continuously differentiable normalized face value. The radial root gives a polar integral over a fixed compact set. At the angular zeros the first variation of the mixed weight vanishes, so replacing its changing sign by the sign at contact incurs o(t²) error. The theorem identifies the zero-cutoff coefficient with half the second time derivative at zero of that fixed-sign integral. Its face-level extension agrees with E(m)/d² throughout the stated window along the ray. The common-reference secant supplies the linear dependence on ℓ.

For λ>W′(0), the gap is positive at sufficiently small times. At the cancelling slope the linear term vanishes. The value and sign of the remaining zero-cutoff coefficient require evaluation of the second derivative.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate](../../../ContactBranchActiveRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate](../BandRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates](../ChartRates.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow](../ChartWindow.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass](../FirstVariation/ChartMass.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ClippingRadius](../FirstVariation/ClippingRadius.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ReferenceChart](../FirstVariation/ReferenceChart.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData](../FirstVariation/SmoothData.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient](../FirstVariation/TimeCoefficient.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference](../FixedReference.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell](../PolarShell.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecantRate](../SecantRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction](../VolumeReduction.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume](../../FaceMinimumChartVolume.md)
