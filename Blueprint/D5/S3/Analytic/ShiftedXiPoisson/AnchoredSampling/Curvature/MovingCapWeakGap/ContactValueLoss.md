# Loss from the upper-depth constraint

## Abstract

Minimum Hessian value at moving-cap contact

**Theorem 1.1 (Uniform value loss and its critical-window limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactValueLoss.moving_cap_contact_value_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactValueLoss.moving_cap_contact_value_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the radial root ρ, take c=ρ/(1−tW) and weights (1,0,t⁵). Let Q be the global minimum over capped depths and unit directions, and let Qstat be the diagonal baseline plus t² times the smooth reduced profile evaluated at its locally unique stationary branch. This evaluation uses the smooth extension even where the stationary depths violate the upper cap.

The contact threshold satisfies W⋆(0)=k. Near (0,k) with t>0, every global minimizer has upper depth one exactly when W≤W⋆(t). For every ε∈(0,1), in a sufficiently small such neighborhood, Q−Qstat lies between (1−ε) and (1+ε) times Ct² max(0,W⋆(t)−W)², where C=5AD/(5A+D), A=A(ρ,1) is the anchor scale coefficient, and D=D(ρ,ρ,1) is the radial coefficient.

Exact direction reduction transfers the global minimum to the local profile with feasible depths r≤q. At (t,W,r,q)=(0,k,k,k), the depth Hessian is diagonal with entries 10A and 2D. Continuity and positive definiteness bound the Taylor increment from the stationary branch by relative multiples of the corresponding quadratic form. The weighted projection onto r≤q costs C times the squared positive part of the constraint violation. The transverse derivative at contact converts this violation into the offset below W⋆ with arbitrarily small relative error.

Along a path with (W(t)−k)/t tending to λ as t decreases to zero, (Q−Qstat)/t⁴ tends to C max(0,W⋆′(0)−λ)². The estimate includes equality at contact and implies zero loss on the side where the stationary branch is feasible.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactValueLoss.moving_cap_contact_value_loss`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit](ContactDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope](ContactSlope.md)
