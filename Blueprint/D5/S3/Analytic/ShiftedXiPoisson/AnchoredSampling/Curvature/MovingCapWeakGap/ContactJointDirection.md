# Hessian excess above the attained minimum

## Abstract

Joint depth and angle error near moving-cap contact

**Theorem 1.1 (The error at the attained minimizing line).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection.moving_cap_joint_depth_direction_error`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection.moving_cap_joint_depth_direction_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root ρ use the cap c=ρ/(1−tW) and weights (1,0,t⁵). For each η>0 there are fixed positive R and α. For (t,W) near (0,k) with t>0 let (z⋆,d⋆) be an actual optimizer with joint infimum Q. Write z⋆=(r⋆,q⋆) for its scaled depths and μ for the contact multiplier. It satisfies μ≥0 and μ(r⋆−q⋆)=0.

For scaled depths z=(r,q) within R of (k,k) with r≤q and any unit direction d, let H be the actual Hessian value. Its normalized excess (H−Q)/t² differs from μ(q−r)+5A(r−r⋆)²+D(q−q⋆)²+G₀b² by at most η((r−r⋆)²+(q−q⋆)²+b²), where b=det(d⋆,d)/t. Here G₀ is the positive zero-scale directional diagonal separation at contact, and A,D are the anchor and radial coefficients.

Every feasible sample with H<Q+αt² has scaled depths in this neighborhood and satisfies the same estimate. At fixed depths the directional excess is the spectral gap times the squared sine to the pointwise minimizing line. The signed angular coordinate changes by at most a constant times t² times the depth displacement when the reference line is moved to the actual minimizing depths. This bound and continuity of the spectral gap absorb the change of reference line in the stated error.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactJointDirection.moving_cap_joint_depth_direction_error`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactNearMinimizer](ContactNearMinimizer.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
