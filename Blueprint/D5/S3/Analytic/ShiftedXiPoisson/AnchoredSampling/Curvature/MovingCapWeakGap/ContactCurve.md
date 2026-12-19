# Transition between cap contact and an interior optimum

## Abstract

Exact contact of the moving upper depth

**Theorem 1.1 (Exact contact and joint attainment).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve.moving_cap_contact_curve`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve.moving_cap_contact_curve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a root ρ of the radial numerator, set A=anchorScaleCoefficient(ρ,1), b=leadingGap(ρ,1) and k=(3b/(2A))^(1/5). Use weights (1,0,t⁵) and cap c=ρ/(1−tW). Minimize the Hessian over normalized depths 0<u<v≤1 and Euclidean unit directions.

A function W⋆ is C² at zero and W⋆(0)=k. For every (t,W) sufficiently close to (0,k) with t>0, the infimum is attained at a unique depth pair and at precisely two opposite unit directions there. The upper depth v equals one exactly when W≤W⋆(t).

In scaled half-gap and mean-deficit coordinates (r,q), the cap constraint is q≥r. The reduced depth Hessian at the limiting stationary point (k,k) is diagonal with entries 10A and 2D, where D=radialCoefficient(ρ,ρ,1). The implicit function theorem gives a stationary point that equals (k,W) at t=0 for W near k. The W derivative of its deficit minus half-gap equals one at (0,k), giving W⋆.

Positive curvature persists locally. Uniform localization puts the entire sublevel of width t⁵ inside a compact feasible region within that neighborhood. The local minimum exists there and equals the global infimum. An interior minimum must be the unconstrained stationary point. When that point is strictly feasible, strict convexity makes it the unique feasible minimum.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve.moving_cap_contact_curve`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization](../FiniteScaleWeakGapLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap](../ProfileHalfGap.md)
