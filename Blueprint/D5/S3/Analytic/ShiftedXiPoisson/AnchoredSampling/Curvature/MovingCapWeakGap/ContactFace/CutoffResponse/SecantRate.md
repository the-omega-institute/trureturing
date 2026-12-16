# Rate for the whole-chart cutoff secant

## Abstract

Rate for the whole-chart cutoff secant

**Theorem 1.1 (Linear error in the uniform cutoff secants).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecantRate.moving_cap_fixed_reference_uniform_secant_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecantRate.moving_cap_fixed_reference_uniform_secant_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root and L>0. In one above-contact window, pick any attaining reference and use the unique interior minimizer m on the closed face interval in both strict cutoffs Q+t²E(m)+t⁴d²ℓ, with d=w−W(t)>0. The volume V(ℓ) is the signed-chart measure of the symmetric difference of the two branch gates.

There is a constant C>0 such that, for all distinct ℓ₁,ℓ₂ in [−L,L], the absolute error of [V(ℓ₂)−V(ℓ₁)]/[t³d³(ℓ₂−ℓ₁)] from 16k√a/(G√H) is at most C(t+|w−k|), where a=HD/(H+D). The constant and window are uniform over the attaining references, the cutoff pair and d/t.

If the radial shell on a ray contains a point in the excluded half-plane, its crossing coordinate r on the actual face satisfies (E(r)−E(m))/d²=O(t²). Quadratic growth confines the crossings to an interval of length O(t) along the face in the coordinates scaled by d. The angular measure of the discarded directions is O(t). On the remaining rays the normalized radial integral has an O(t+|w−k|) error, and the angular slice comparison contributes O(d²t²) after division by the energy band width.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecantRate.moving_cap_fixed_reference_uniform_secant_rate`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate](../../ContactBranchActiveRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate](BandRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates](ChartRates.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow](ChartWindow.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference](FixedReference.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell](PolarShell.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction](VolumeReduction.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/FaceMinimumChartVolume](../FaceMinimumChartVolume.md)
