# Cubic correction at the weight sign change

## Abstract

The ellipse weight sign change

**Theorem 1.1 (The first correction to the signed cap).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseSignChange.contact_profile_sign_change_cubic_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseSignChange.contact_profile_sign_change_cubic_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For H,D,G₀>0 and real k, set b=1/√H, C=√(1/H+1/D) and a=HD/(H+D). Write B(L)=[16k/(3G₀√(H+D))](1−aL²)^(3/2). As δ tends to zero from above, [Φ(C)−Φ(b−δ)−B(b−δ)]/δ³ tends to 8Dk/(3G₀).

The signed weight −v gives B. On the omitted region with v>0, the absolute weight adds 2v. At height v between zero and δ, the width is the positive part of b√(1−Dv²)−(b−δ+v). Its weighted integral lies between (δ−bDδ²)³/6 and δ³/6 for sufficiently small positive δ. The two bounds divided by δ³ have limit 1/6.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseSignChange.contact_profile_sign_change_cubic_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess](ContactBranchSmallExcess.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit](ContactProfileEllipseDeficit.md)
