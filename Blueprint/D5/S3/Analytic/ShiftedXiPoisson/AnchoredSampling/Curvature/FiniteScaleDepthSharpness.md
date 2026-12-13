# Depth exponent at the radial threshold

## Abstract

Sharp finite-scale depth estimates for weak-gap samples

**Theorem 1.1 (A feasible sample family attaining the square-root depth scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDepthSharpness.finite_scale_depth_exponent_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDepthSharpness.finite_scale_depth_exponent_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be the real root of the anchor cubic and fix the cap c=ρ. Use weights (1,0,t⁵), the positive minimizer z of F₀(y)=(A+D)y²+b/y³, and P(0)=F₀(z). For ε>0 sufficiently small, put t=ε³, g=t z(1+ε), m=1−g, and take the anti-diagonal Euclidean unit direction. This gives a feasible separated sample with Hessian H. If Q is the infimum over all admissible samples at the same cap and weights, there is a uniform C≥0 with 0<Δ=t+(H−Q)/(t²P(0))≤Cε². Both |g/(t z)−1| and |m−(1−t z)|/(t z) equal ε.

For r≥1 the relative scalar excess equals (r−1)² times (3r³+6r²+4r+2)/(5r³). The factor is bounded above by three. Apply the local anti-diagonal upper estimate at r=1+ε and the lower estimate for Q. Their finite-scale errors have order t. With t=ε³ the relative excess is at most a constant times ε². The resulting samples rule out a uniform O(Δᵅ) bound for either depth error when α>1/2.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDepthSharpness.finite_scale_depth_exponent_witness`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum](FiniteScaleWeakGapInfimum.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeightedComparison](FiniteScaleWeightedComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap](ProfileHalfGap.md)
