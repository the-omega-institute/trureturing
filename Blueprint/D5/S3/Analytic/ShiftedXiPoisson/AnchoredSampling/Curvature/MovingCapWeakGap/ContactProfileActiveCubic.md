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

**Theorem 1.2 (The fifth-order term as the negative offset diverges).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_quintic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_quintic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the leading term and the cubic term from Φ(−ℓ), then multiply by ℓ⁵. The result tends to k(H+D)²(3D²−6HD−H²)/(24G₀H³D⁴). On H=D this becomes −2k/(3G₀H³).

Write z=ℓ³(Q−q) on the clipping region. The scaled integrand converges on a fixed compact interval and is bounded by a constant. Its integral contributes at fifth order. The support equation gives the other fifth-order contribution. A coefficient for the original normalized volume requires an error of order o(ℓ⁻⁵).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_cubic`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic.contact_profile_active_quintic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess](ContactBranchSmallExcess.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
