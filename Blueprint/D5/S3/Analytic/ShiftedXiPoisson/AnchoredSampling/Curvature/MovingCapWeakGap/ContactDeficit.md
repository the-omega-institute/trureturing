# Uniform growth across the threshold

## Abstract

Upper-depth deficit at moving-cap contact

**Theorem 1.1 (Uniform deficit and the critical-window limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the radial root ρ, use c=ρ/(1−tW), weights (1,0,t⁵), and the threshold W⋆ with W⋆(0)=k and the derivative given by the contact slope theorem. The global infimum over capped unit directions is attained near (0,k) for positive t. For every ε∈(0,1), all minimizing upper depths v there satisfy (1−ε)t max(0,W−W⋆(t)) ≤ 1−v ≤ (1+ε)t max(0,W−W⋆(t)) on a sufficiently small neighborhood.

On the noncontact side, localization and exact direction reduction put the global minimizing depths at an interior local minimum of the reduced profile. Its gradient vanishes, so local uniqueness identifies the scaled depths with the stationary branch (r,q). The upper-depth deficit is t(q−r). The zero-scale section (r,q)=(k,W) gives a transverse derivative of one for q−r, and q−r vanishes at the threshold. Local Lipschitz continuity of that derivative and the mean value theorem give a constant C such that, for every attaining scaled depth (r,q), the error |q−r−max(0,W−W⋆(t))| is at most C(t+|W−k|) max(0,W−W⋆(t)) near (0,k) with t>0. On the contact side, q−r and the offset's positive part are both zero.

Along any path with (W(t)−k)/t tending to λ as t decreases to zero, the normalized deficit (1−v)/t² tends to max(0,λ−W⋆′(0)). This applies to any selection of global minimizers along the path. The uniform estimate also covers W−W⋆(t)=o(t).

**Lemma 1.2 (Local reduction of every global minimizer).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each sufficiently small ball around (k,k), take parameters in a neighborhood of (0,k) that can depend on the radius, with t>0. The scaled depths of every global Hessian minimizer lie in the feasible part r≤q and minimize the reduced profile there. Adding the diagonal baseline to the reduced value multiplied by t² gives the attained global minimum.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope](ContactSlope.md)
