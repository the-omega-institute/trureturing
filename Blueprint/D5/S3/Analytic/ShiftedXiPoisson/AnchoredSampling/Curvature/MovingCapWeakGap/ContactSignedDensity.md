# Two inverse angles at a finite threshold

## Abstract

The signed density of the physical Hessian sublevel

**Theorem 1.1 (Exact finite-scale joint density).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity.moving_cap_contact_signed_density`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity.moving_cap_contact_signed_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use t>0, a cap in [0,1], and weights (1,0,t⁵). Sample the ordered depths and the full circle with Lebesgue measure. Keep samples whose directional Hessian lies below the given threshold. The observed coordinates are the scaled depths (r,q) and signed angle b=det(d,d_sample)/t from a fixed unit reference direction d.

For |tb|<1, the two inverse angles are arcsin(tb) and π−arcsin(tb). Each branch contributes density 2t³/√(1−(tb)²) if the restored depths are feasible and the branch direction passes the Hessian threshold. The density vanishes outside |tb|<1. The endpoint angles have zero Lebesgue measure.

The affine depth map contributes a factor 2t². On each arc the inverse sine gives the remaining factor t/√(1−(tb)²). The equality holds as an identity of measures before normalization. A finite positive conditioning mass gives the conditional probabilities by dividing the integral over each Borel event by the total mass.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSignedDensity.moving_cap_contact_signed_density`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSublevelVolume](ContactSublevelVolume.md)
