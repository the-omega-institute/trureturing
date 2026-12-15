# The strongly active contact regime

## Abstract

Signed angular disagreement below the moving contact threshold

**Theorem 1.1 (Disagreement volume when the setback dominates the square root of the excess).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit.strongly_active_branch_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit.strongly_active_branch_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root ρ, let H=5·anchorScaleCoefficient(ρ,1), D=radialCoefficient(ρ,ρ,1), B=leadingGap(ρ,1), k=(15B/(2H))^(1/5), and G₀=jointSeparation(ρ,(0,k,k)). The local contact threshold W* is twice continuously differentiable at zero and W*(0)=k. For all sufficiently near (t,w) with t>0, the Hessian infimum Q is attained. All optimizers share a restored depth pair, and its upper depth is one exactly when w≤W*(t).

Let the cap be ρ/(1−tw) and the weights be (1,0,t⁵). In signed coordinates (r,q,b), let E be the set with |tb|<1 where exactly one of arcsin(tb) and π−arcsin(tb) passes the depth and strict Hessian tests at Q+s²t². The tests use restored depths (1−t(q+r),1−t(q−r)). Let w tend to k and s tend to zero through positive values as t tends to zero from above. If d=W*(t)−w(t) satisfies d/s→+∞, then d·vol(E)/(ts⁴)→2k/(G₀H) for every eventually attaining reference direction. Here vol is Lebesgue measure on the signed coordinates.

The optimizer lies at r*=q*. With a=HD/(H+D), the contact multiplier satisfies μ/d→2a. The coordinates r=r*+su and q=q*+su+(s²/d)z have area factor s³/d and feasible normal coordinate z≥0. The scaled even excess tends to (H+D)u²+2az. The rotated mixed entry vanishes at the reference and its two-point estimate, divided by t²s, tends to 2Dku.

The reflected slice width divided by ts tends to 8Dk|u|/G₀ inside the limiting region and zero outside it, away from a null boundary. Coercivity bounds the support in both u and z, and the mixed-entry estimate bounds the normalized widths uniformly. Dominated convergence reduces the constant to the weighted area of the region z≥0, (H+D)u²+2az<1. Integrating |u| gives 1/(4a(H+D)). Reversing the reference direction preserves the disagreement event.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit.strongly_active_branch_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit](ContactBranchJointLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection](ContactJointDirection.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier](ContactMultiplier.md)
