# Uniform growth across the threshold

## Abstract

Upper-depth deficit at moving-cap contact

**Theorem 1.1 (Uniform deficit and the critical-window limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the radial root ρ, use c=ρ/(1−tW), weights (1,0,t⁵), and the threshold W⋆ with W⋆(0)=k and the derivative given by the contact slope theorem. The global infimum over capped unit directions is attained near (0,k) for positive t. For every ε∈(0,1), all minimizing upper depths v there satisfy (1−ε)t max(0,W−W⋆(t)) ≤ 1−v ≤ (1+ε)t max(0,W−W⋆(t)) on a sufficiently small neighborhood.

The quantitative feasible-face estimate gives the relative deficit bound after multiplication by t and restriction to a neighborhood where C(t+|W−k|)≤ε.

Along any path with (W(t)−k)/t tending to λ as t decreases to zero, the normalized deficit (1−v)/t² tends to max(0,λ−W⋆′(0)). This applies to any selection of global minimizers along the path. The uniform estimate also covers W−W⋆(t)=o(t).

**Theorem 1.2 (Quantitative feasible-face estimate).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_face_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_face_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root, the twice continuously differentiable contact curve W⋆ has the value and slope given by the contact slope theorem. Near (0,k), for positive t, the capped Hessian attains its infimum. All attaining depths agree and have upper depth one precisely when W≤W⋆(t). For every attaining scaled depth (r,q), there is a common C≥0 such that |q−r−max(0,W−W⋆(t))|≤C(t+|W−k|) max(0,W−W⋆(t)).

Above the contact curve, the minimizing scaled depths are on the interior stationary branch. The zero-scale section (r,q)=(k,W) gives a transverse derivative of one for q−r. The gap vanishes on the curve, so the mean value theorem and local Lipschitz continuity of the derivative give the relative bound. Below or on the curve, both gap terms are zero.

**Lemma 1.3 (Local reduction of every global minimizer).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each sufficiently small ball around (k,k), take parameters in a neighborhood of (0,k) that can depend on the radius, with t>0. The scaled depths of every global Hessian minimizer lie in the feasible part r≤q and minimize the reduced profile there. Adding the diagonal baseline to the reduced value multiplied by t² gives the attained global minimum.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_cap_contact_face_rate`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope](ContactSlope.md)
