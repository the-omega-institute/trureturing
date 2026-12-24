# One-sided second derivatives at contact

## Abstract

Jump in the moving-cap Hessian value's second derivative

**Theorem 1.1 (Positive curvature jump at each sufficiently small positive scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature.moving_cap_curvature_jump_at_contact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature.moving_cap_curvature_jump_at_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root ρ, set c=ρ/(1−tW) and use weights (1,0,t⁵). The attained directional Hessian infimum is Q(t,W). The contact curve W⋆ is the local threshold below and at which every minimizing sample has upper normalized depth 1.

At W=W⋆(t), let H be the depth Hessian of the reduced profile, with entries a,b,b,c in the two depth coordinates, and let v be the W derivative of the free stationary depth pair. For fixed sufficiently small t>0 the two one-sided derivatives of ∂WQ exist. The left derivative minus the right derivative is t² times (ac−b²)(v₁−v₂)²/(a+2b+c).

The active diagonal branch and the free branch agree at contact. Differentiating the two stationarity equations and using the same depth Hessian gives the coefficient. The normalized jump tends to 10AD/(5A+D), where A is the anchor scale coefficient and D the radial coefficient. Both are evaluated at the radial root. The jump is positive at all sufficiently small positive scales.

**Theorem 1.2 (Rate of the active contact multiplier).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature.moving_cap_active_multiplier_rate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature.moving_cap_active_multiplier_rate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root, put H=5A and let D be the radial coefficient. The root cancels the first radial variation in the reduced profile. The positive center k=(3b/(2A))^(1/5), with b the leading gap coefficient, solves the zero-scale stationarity balance 2Ak⁵=3b. The twice continuously differentiable threshold satisfies W⋆(0)=k. At scale t with offset W⋆(t)−d, for sufficiently small positive t and d, the infimum is attained and every minimizing sample has upper depth 1. Its contact multiplier μ satisfies |μ/d−2HD/(H+D)|≤C(t+d) for a common constant C.

At d=0 the active branch meets the free stationary depth pair, so μ vanishes. Differentiate the active stationarity equation in d and apply the mean-value theorem to the smooth multiplier. This bounds the normal linear term in the rescaled energy.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature.moving_cap_active_multiplier_rate`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature.moving_cap_curvature_jump_at_contact`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapDerivative](ContactCapDerivative.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit](ContactDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier](ContactMultiplier.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
