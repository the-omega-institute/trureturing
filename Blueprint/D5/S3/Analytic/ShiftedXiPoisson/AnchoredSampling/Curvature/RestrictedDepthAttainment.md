# Unique global attainment at the radial threshold

## Abstract

Exact depth minimizer in the anti-diagonal direction

**Theorem 1.1 (Attainment and displacement of the restricted depth optimum).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RestrictedDepthAttainment.restricted_depth_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RestrictedDepthAttainment.restricted_depth_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be the real root of 40−76c+53c²−24c³. For the weights (1,0,t⁵) and unit direction (−1,1)/√2, let H_t be the cap-normalized Hessian on depths 0<u<v≤1. Let F(r)=(a(1)+d(1))r²+b(1)/r³ for r>0, with a=anchorScaleCoefficient(ρ,·), d=radialCoefficient(ρ,ρ,·), and b=leadingGap(ρ,·).

There is a positive minimizer z of F and a depth ratio y with y(0)=z that is C² at zero and solves ∂ᵣS(t,y(t))=0 near t=0, where S is the smooth boundary profile given by (H_t(1−2tr,1)−diagonalCurvature(ρ,1))/t² at feasible positive scales. The branch satisfies y′(0)=−M/F″(z), where M=−3z²(a′(1)+d′(1))+2b′(1)/z³ and F″(z)=2(a(1)+d(1))+12b(1)/z⁵. For every sufficiently small t>0, x_t=(1−2ty(t),1) is feasible. Its value attains the infimum, and every other feasible depth pair has strictly larger value.

The finite-scale bounds place every point below the restricted infimum plus t⁵ in the same neighborhood of the limiting depth ratios. For interior depths in this sublevel set, reducing the normalized mean deficit to its feasible boundary value at fixed half-gap strictly lowers the Hessian. In the same neighborhood on the boundary, the stationary branch is a strict minimum by the positive second derivative in the half-gap ratio. Points arbitrarily close to the infimum belong to the same sublevel set, which makes the comparison exact. The assertion concerns the fixed anti-diagonal direction.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/RestrictedDepthAttainment.restricted_depth_attainment`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization](BoundaryDepthOptimization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization](FiniteScaleWeakGapLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain](GlobalDirectionGain.md)
