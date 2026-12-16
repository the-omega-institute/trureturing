# A clipped integral for local reflected disagreement

## Abstract

Reflected disagreement volume in a rescaled box

**Theorem 1.1 (The normalized volume and its finite-parameter error).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume.actual_reflected_box_volume`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume.actual_reflected_box_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root and a box with B > 0, |u|, |b| ≤ B and 0 ≤ v ≤ B. For t > 0 and (t,w) sufficiently close to (0,k) with d = w − W(t) > 0, choose any attaining reference for the capped Hessian infimum Q. Let m be its unique interior minimizer of the fixed-reference face energy on the closed face interval and let Eₘ be its normalized excess. The two strict gates accept feasible points whose line Hessian values at arcsin(t²db) and π − arcsin(t²db) are below Q + t²Eₘ + t⁴d²ℓ.

Map the box to signed chart coordinates as (m + td u, m + td u + t²d v, td b). The centered reflected energy theorem gives feasible restored depths and |t²db| < 1 throughout that image. The map has absolute volume factor t⁴d³. Measure the symmetric difference of the strict gates inside the image in these signed coordinates. On the rescaled box the model thresholds are c±(u,b) = ((H + D)u² + G₀b² ∓ 4kab − ℓ)/(2a), with a = HD/(H + D) and c₊ for the arcsin branch. The model volume integrates the absolute difference of the two thresholds clipped to [0,B] over the base square.

If the two normalized Hessian energies each have uniform model error at most η, the actual volume divided by t⁴d³ differs from that integral by at most 8B²η/a. The two comparisons can change only in strips of length at most η/a in the v direction. The centered reflected energy theorem supplies both uniform energy estimates. As (t,w) tends to (0,k) with t > 0 and d > 0, the normalized volume converges to the clipped integral on each fixed box for every attaining reference. The parameter window for any fixed tolerance works for every real ℓ.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume.actual_reflected_box_volume`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume](../ContactBranchDisagreementVolume.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold](AngularThreshold.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedEnergyLimit](ReflectedEnergyLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity](../ContactSignedDensity.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume](../ContactSublevelVolume.md)
