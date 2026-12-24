# Exact joint minimizers at small positive scales

## Abstract

Joint depth and direction attainment at the radial threshold

**Theorem 1.1 (Joint minimizers and displacement from the anti-diagonal optimum).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDepthDirection.joint_depth_direction_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDepthDirection.joint_depth_direction_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the root ρ of the radial numerator, use weights (1,0,t⁵) and the cap-normalized Hessian on depths 0<u<v≤1 and Euclidean unit directions. Write A=anchorScaleCoefficient(ρ,1), D=radialCoefficient(ρ,ρ,1) and b=leadingGap(ρ,1). The common limiting half-gap ratio z>0 minimizes F₀(r)=(A+D)r²+b/r³ and satisfies 2(A+D)z⁵=3b.

For every sufficiently small positive t, there is exactly one joint minimizing depth pair (1−2ty_J(t),1). Exactly two opposite unit directions minimize there. Write the positively oriented one as a(t)e_m+g(t)e_g with g(t)>0, where e_m=(1,1)/√2 and e_g=(−1,1)/√2. Then a(t)/t²→−K/G. Here K=ρ(−76+106ρ−72ρ²)z²/(2(1−ρ)²) and G>0 is the collision value of the mean diagonal minus the gap diagonal.

The branch y_J and the exact anti-diagonal minimizing branch y_g are C² at zero, take value z there, and both have derivative −M/F₀″(z). With a=anchorScaleCoefficient(ρ,·), d=radialCoefficient(ρ,ρ,·), and b(·)=leadingGap(ρ,·), the mixed derivative is M=−3z²(a′(1)+d′(1))+2b′(1)/z³. The radial displacement satisfies (y_J(t)−y_g(t))/t²→4K²/(zGF₀″(z)).

On the joint sublevel set below the infimum plus t⁵, both scaled depth coordinates approach z uniformly. The direction matrix has a positive diagonal separation there. Minimizing on the unit circle gives one line of equality and subtracts a smooth correction of order t⁴ from the anti-diagonal Hessian. In the normalized objective the correction is divisible by t². The deficit derivative is still positive near the limiting point, and the boundary second radial derivative remains positive. These comparisons apply on the localized sublevel and, using points arbitrarily close to the infimum, classify its exact minimizers.

On the boundary, the zero-scale gain coefficient varies as r⁴. Apply the mean-value theorem between the two radial stationary branches. The intermediate point tends to z and the limiting denominator is F₀″(z). The result applies at the radial root and along the specified positive scale path with cap one.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDepthDirection.joint_depth_direction_attainment`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization](BoundaryDepthOptimization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization](FiniteScaleWeakGapLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/JointDirectionReduction](JointDirectionReduction.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RestrictedDepthAttainment](RestrictedDepthAttainment.md)
