# Exact deficit and its rate at saturation

## Abstract

The weighted cap before saturation

**Theorem 1.1 (Exact deficit of the contact profile).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit.contact_profile_ellipse_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit.contact_profile_ellipse_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For H,D,G₀>0 and real k, let a=HD/(H+D) and C=√(1/H+1/D). For 1/√H≤L≤C, the weighted contact profile satisfies Φ(C)−Φ(L)=[16k/(3G₀√(H+D))](1−aL²)^(3/2).

At p=u−v>L, the ellipse condition forces v<0. The area-preserving coordinates p=u−v and x=v+Hp/(H+D) give energy ap²+(H+D)x² and weight Hp/(H+D)−x. The odd term integrates to zero on each symmetric x-section. Integrating the remaining section widths up to p=C gives the formula.

**Theorem 1.2 (The approach to the plateau from below).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit.contact_profile_ellipse_deficit_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit.contact_profile_ellipse_deficit_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same assumptions, (Φ(C)−Φ(C−e))/e^(3/2) tends to [16k/(3G₀√(H+D))](2/C)^(3/2) as e tends to zero from above.

The exact formula applies eventually. Its base factors as 1−a(C−e)²=e·a(2C−e), with aC²=1. Divide by the positive power of e and take the continuous limit of the remaining factor.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit.contact_profile_ellipse_deficit`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit.contact_profile_ellipse_deficit_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess](ContactBranchSmallExcess.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
