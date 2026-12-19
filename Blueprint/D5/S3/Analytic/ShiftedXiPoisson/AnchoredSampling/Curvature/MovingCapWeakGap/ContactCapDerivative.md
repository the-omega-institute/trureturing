# Differentiating the attained minimum in the cap offset

## Abstract

Derivative of the moving-cap Hessian value

**Theorem 1.1 (Local derivative at every minimizing depth pair).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapDerivative.moving_cap_hessian_value_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapDerivative.moving_cap_hessian_value_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root ρ take c(W)=ρ/(1−tW) and weights (1,0,t⁵). The directional Hessian infimum Q(t,W) is taken over depths 0<u<v≤1 and Euclidean unit directions. With A the anchor scale coefficient and B the leading gap at (ρ,1), let k=(3B/(2A))^(1/5). For t>0 near (0,k) the infimum is attained and all minimizers have one depth pair.

For fixed t in this range, the derivative of Q in W equals 5t D₀(ρ,1)/(1−tW)⁶ plus t² times the W partial derivative of the same-cap reduced profile evaluated at the scaled minimizing depths. Here D₀(c,m) is the diagonal curvature, and the partial derivative holds the two scaled depth coordinates fixed. The derivative with respect to c is the offset derivative multiplied by ρ/(tc²), from W=(1−ρ/c)/t. Both derivatives are two-sided at the contact threshold.

The minimizing depths lie in a common compact subset of the half-space r≤q. Strict convexity gives a unique minimizer on that subset. The minimizer varies continuously by compactness and joint continuity of the profile. The competing minimizing points at nearby offsets bound the change in value from both sides, and the profile derivative is continuous in offset and depth. The baseline curvature differentiates explicitly because c(W)(1−tW)=ρ.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapDerivative.moving_cap_hessian_value_derivative`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit](ContactDeficit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactMultiplier](ContactMultiplier.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfile](ContactProfile.md)
