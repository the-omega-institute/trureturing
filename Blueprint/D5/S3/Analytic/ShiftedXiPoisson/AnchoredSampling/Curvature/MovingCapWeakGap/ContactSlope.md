# First-order motion at the radial threshold

## Abstract

Slope of the moving upper-depth contact threshold

**Theorem 1.1 (Time derivative of the gradient on the zero-time stationary line).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope.stationary_gradient_time_jet`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope.stationary_gradient_time_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For radial parameter ρ in (0,1) and positive balanced depth k, the time derivative of the gradient at the fixed depth pair (k,w) has components 10Akw and k²α+γ/k³. Here α=7A−ρA′ and γ=2b−ρb′, with the cap derivatives taken at mean depth one. Balance means 2Ak⁵=3b. The second component is independent of the offset w.

**Theorem 1.2 (Exact derivative and interior side at the nominal offset).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope.moving_cap_contact_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope.moving_cap_contact_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a root ρ of the radial numerator, set A=anchorScaleCoefficient(ρ,1), b=leadingGap(ρ,1), D=radialCoefficient(ρ,ρ,1), and k=(3b/(2A))^(1/5). Write Aₘ and bₘ for the derivatives of the first two coefficients in mean depth at cap ρ and mean depth one.

With cap c=ρ/(1−tW) and weights (1,0,t⁵), the joint Hessian has a unique optimal depth pair and precisely two opposite optimal unit directions there for small positive t and W near k. Its upper depth is one exactly when W≤W⋆(t). The C² threshold satisfies W⋆(0)=k and W⋆′(0)=−k²−(k²Aₘ+bₘ/k³)/(2D)<0. Thus W⋆(t)<k for sufficiently small positive t, and the optimum at W=k has upper depth strictly below one.

In the reduced coordinates (r,q), the outer regularized residue has zero first derivative in the depth gap at zero. The direction correction also has zero time derivative there. Differentiating the reduced profile in time and using symmetry of the second derivative gives the time derivative of the depth gradient at (t,W,r,q)=(0,k,k,k). Its components are 10Ak² and −k²Aₘ−bₘ/k³.

Along contact, q=r. The depth block of the derivative of the gradient is diag(10A,2D), and the offset derivative is (0,−2D). The first stationary equation gives r′(0)=−k². The second gives W⋆′(0). The root bracket places ρ in [4/5,5/6], on which the polynomial obtained by clearing the positive denominators of 2D+Aₘ+(2A/3)bₘ/b is strictly positive.

Localization places global minimizers in the neighborhood where the reduced depth objective is strictly convex. Exact direction reduction transfers their optimality to that objective with q≥r. The affine constraint is active exactly when the unconstrained stationary branch lies on or beyond the boundary.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope.moving_cap_contact_slope`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactSlope.stationary_gradient_time_jet`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization](../BoundaryDepthOptimization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial](../FixedCapAnchorRadial.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
