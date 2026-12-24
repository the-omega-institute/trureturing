# Exact correction for a nonnegative cut

## Abstract

The positive-height correction to the ellipse deficit

**Theorem 1.1 (The weighted correction below the sign threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseExactCorrection.contact_profile_exact_positive_correction`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseExactCorrection.contact_profile_exact_positive_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For H,D,G₀>0, real k and 0≤L≤b=1/√H, set a=HD/(H+D), C=√(1/H+1/D), and V=[√(H+D−HDL²)−HL]/(H+D). Write B(L)=[16k/(3G₀√(H+D))](1−aL²)^(3/2). Then Φ(C)−Φ(L)−B(L) equals (16Dk/G₀){b[1−(1−DV²)^(3/2)]/(3D)−LV²/2−V³/3}.

The energy H(L+v)²+Dv² is strictly increasing for v≥0 and reaches one at V. For 0<v<V, the omitted horizontal section has width b√(1−Dv²)−L−v. Integrating this width against v gives the correction, including the empty positive-height region at L=b.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseExactCorrection.contact_profile_exact_positive_correction`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchSmallExcess](ContactBranchSmallExcess.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseDeficit](ContactProfileEllipseDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileEllipseSignChange](ContactProfileEllipseSignChange.md)
