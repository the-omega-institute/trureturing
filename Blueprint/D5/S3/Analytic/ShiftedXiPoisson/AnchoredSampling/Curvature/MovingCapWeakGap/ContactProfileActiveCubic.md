# The tilted contact-profile endpoint

## Abstract

Cubic correction at the tilted endpoint

**Theorem 1.1 (The next term as the negative offset diverges).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For H,D,G₀>0 and real k, let Φ be the weighted contact profile. As ℓ tends to positive infinity, ℓ³[Φ(−ℓ)−2k/(G₀Hℓ)] tends to k(H+D)(H−D)/(3G₀H²D²). The coefficient vanishes when H=D.

The shear q=v−u and completion of the square give intervals with radius r and a translated weight |x+mq|, where m=H/(H+D). The section integral is r²+(mq)²−max(0,mq−r)². The quadratic identity for the positive support endpoint evaluates the polynomial contribution. The clipping term has height of order ℓ⁻² and width of order ℓ⁻³. A correction to the original disagreement volume requires a separate approximation rate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_cubic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess](ContactBranchSmallExcess.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
