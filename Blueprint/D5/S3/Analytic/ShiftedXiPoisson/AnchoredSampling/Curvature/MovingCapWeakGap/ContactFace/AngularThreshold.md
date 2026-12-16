# Difference of the attained thresholds

## Abstract

Angular optimization on the upper cap face

**Theorem 1.1 (Leading angular correction above contact).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold.moving_cap_angular_threshold_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold.moving_cap_angular_threshold_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a radial root ρ and the contact center k. The positive depth weights are H=5A and the radial coefficient D. The limiting eigenvalue gap G₀ is jointSeparation ρ (0,k,k). There are R, δ>0 and C≥0 depending only on ρ. For 0<t<δ and |w−k|<δ, the capped Hessian attains its infimum. All attainers share the same scaled depth x. Their restored upper depth equals one exactly when w≤W⋆(t). Here W⋆(0)=k and W⋆ is twice continuously differentiable at zero. Above that contact curve, put d=w−W⋆(t)>0.

At each face sample (r,r), E(r) is the normalized excess in the minimizing reference direction at x. F(r) is the direction-optimized profile at (r,r) minus that profile at x. On the same interval I=[k−R,k+R], each energy has a unique interior minimizer. The quantity (min E−min F)/(t²d²) differs from 4D²k²H²/[G₀(H+D)²] by at most C(t+|w−k|).

The first variation of the reduced energy locates its face minimizer relative to the weighted projection of the common attaining depth. The fixed-reference minimizer satisfies the corresponding displacement estimate. The two minimizing inequalities bound the difference of the minima by the pointwise corrections at those two depths.

The pointwise correction is t² times the sample eigenvalue gap times the squared axis contrast. The sample derivative of the contrast at contact has second-coordinate coefficient 2Dk/G₀. Since the contrast vanishes at the reference depth, the two-point remainder retains a factor of d. The measure of the reflected angular disagreement requires the mixed-entry gate.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/AngularThreshold.moving_cap_angular_threshold_shift`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementVolume](../ContactBranchDisagreementVolume.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature](../ContactCapCurvature.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit](../ContactDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/UpperFaceMinimum](UpperFaceMinimum.md)
