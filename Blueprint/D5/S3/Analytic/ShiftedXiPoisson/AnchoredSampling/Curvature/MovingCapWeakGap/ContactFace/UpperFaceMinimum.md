# Minimum above the contact curve

## Abstract

The even energy on the upper cap face

**Theorem 1.1 (Unique local minimum and finite-scale rate).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum.moving_cap_upper_face_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum.moving_cap_upper_face_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix ρ with anchorRadialNumerator(ρ)=0. Write H=5A and D for the positive quadratic weights. The local contact curve W⋆ is C² at zero with W⋆(0)=k. There are R, δ>0 and C≥0 depending only on ρ. For 0<t<δ and |W−k|<δ, the capped Hessian attains its infimum, with a common attaining depth whose upper coordinate equals one precisely when W≤W⋆(t). Above the contact curve, put d=W−W⋆(t)>0 and let x be the scaled attaining depth. The normalized reference-direction excess E(r)=normalizedReferenceExcess(ρ,W,(t,x,(r,r))) has a unique minimum over [k−R,k+R], at r⋆∈(k−R,k+R).

The displacement from (Hx₁+Dx₂)/(H+D) is bounded by C(t+|W−k|)d, and the difference between E(r⋆)/d² and HD/(H+D) is bounded by C(t+|W−k|).

At the reference sample, the squared axis contrast and its first derivative in the sample coordinates are zero. Along the face the derivative is strictly increasing in a uniform neighborhood and has opposite signs at x₁ and x₂. Its zero gives the displacement bound. The value estimate compares the actual minimum and the weighted projection against the same quadratic, then uses the finite-scale estimate of the attaining depth gap.

The minimum controls when the even energy can reach the upper cap face. The angular slices also depend on the mixed coefficient.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum.moving_cap_upper_face_minimum`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate](../ContactBranchActiveRate.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](../ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit](../ContactDeficit.md)
