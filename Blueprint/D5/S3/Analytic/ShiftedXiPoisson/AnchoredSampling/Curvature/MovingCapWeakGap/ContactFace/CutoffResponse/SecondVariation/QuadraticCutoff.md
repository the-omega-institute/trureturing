# The quadratic signed cutoff volume

## Abstract

The quadratic signed cutoff volume

**Theorem 1.1 (Uniform quadratic expansion on a fixed contact ray).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the radial numerator vanishes at ρ. Fix a slope λ, set w=k+λt and d=w−W(t), and take small t>0 with d>0. The two strict gates at cutoff Q+t²E(m)+t⁴d²ℓ have symmetric-difference volume V(ℓ). The ratio V(ℓ)/(td³) is C₀+(Aₜ+λA_w)t+(B₀(λ)+16k√a ℓ/(G√H))t²+o(t²). For every fixed bounded interval of ℓ, the remainder is uniform over that interval, all references attaining Q, and all their minima m on the common face interval [k−R,k+R]. For each attaining reference, that minimum exists in the interior and is unique.

At the stationary face, the nonzero second derivative in the minimized coordinate gives a continuously differentiable minimizing branch and a twice continuously differentiable normalized face value. The radial root gives a polar integral over a fixed compact set. At the angular zeros the first variation of the mixed weight vanishes, so replacing its changing sign by the sign at contact incurs o(t²) error. The theorem identifies the zero-cutoff coefficient with half the second time derivative at zero of that fixed-sign integral. Its face-level extension agrees with E(m)/d² for sufficiently small positive times along the ray. The common-reference secant supplies the linear dependence on ℓ.

For λ>W′(0), the gap is positive at sufficiently small times. At the cancelling slope the linear term vanishes. The quadratic term on that ray is determined by the finite coefficient formula below.

**Theorem 1.2 (The second-order coefficient as a finite Taylor sum).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion_with_series`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion_with_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the radial numerator vanishes at ρ. For a fixed ray whose slope differs from the tangent slope of the contact curve, the zero-cutoff coefficient of the smooth polar mass equals a finite sum of Taylor coefficients. The volume expansion applies where the ray lies above the contact curve. The same stationary reference and normalized face level enter the expansion and the finite formula.

Expand the regularized profile through total degree four in time, cap and the two depths. Correct the stationary depths through degree three using the diagonal Hessian. This gives the quadratic Taylor approximations to the contact distance and extended gap ratio. Average the spatial derivatives of the rotated energy and mixed entry to obtain the face and polar series. For the centered face energy with coefficients aᵢⱼ, the quadratic coefficient of its stationary value is a₂₀−a₁₁²/(4(H+D)).

At each angular node, evaluate the polar cutoff at β=√(1/3). Read the two coefficients of the implicit clipping radius from the cutoff series at the contact radius and substitute them into the weight. The separation is positive at contact, so the radical correction contributes no term through degree two. Let L(θ) be the sum of the two resulting weight coefficients at radial nodes 3/5 and 1, multiplied by 125/216 and 1/8, respectively. At each of the four Gauss–Legendre nodes c in the cosine coordinate, use (L(arccos c) − L(−arccos c))/√(1−c²). The difference comes from the sign of the contact weight and the denominator is the Jacobian. Summing these values with the Gauss–Legendre weights gives the coefficient defined by reducedQuadraticCoefficient. Its interval evaluation requires a separate certificate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff.actual_cutoff_quadratic_expansion_with_series`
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
