# The fifth-order term of the tilted contact profile

## Abstract

Fifth-order correction at the tilted endpoint

**Theorem 1.1 (The next term after the cubic correction).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveQuintic.contact_profile_active_quintic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveQuintic.contact_profile_active_quintic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For H,D>0 and real k,G₀, with Lean division by zero giving zero, let Φ be the weighted contact profile and c₃=k(H+D)(H−D)/(3G₀H²D²). As ℓ tends to positive infinity, ℓ⁵[Φ(−ℓ)−2k/(G₀Hℓ)−c₃/ℓ³] tends to k(H+D)²(3D²−6HD−H²)/(24G₀H³D⁴). On H=D the coefficient is −2k/(3G₀H³).

The support equation gives the polynomial term. The coordinate z=ℓ³(Q−q) rescales the clipping loss onto a fixed compact interval. Its limiting integral contributes at fifth order. A coefficient for the original normalized volume requires an error of order o(ℓ⁻⁵).

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveQuintic.contact_profile_active_quintic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveCubic](ContactProfileActiveCubic.md)
