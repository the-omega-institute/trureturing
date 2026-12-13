# The normalized stationary branch

## Abstract

Strict boundary optimization at the radial threshold

**Theorem 1.1 (Strict stationary minimum of the boundary profile).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization.radial_stationary_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization.radial_stationary_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a real root ρ of the radial polynomial and a positive ratio z with 2(a(1)+d(1))z⁵=3b(1). The coefficients a, d, and b are respectively the anchor squared-gap, anchor radial, and leading outer residue coefficients at cap ρ. The normalized boundary profile S is smooth near (0,z). There is a C² branch y through z at t=0 with ∂ᵣS(t,y(t))=0 near zero. For a fixed interval about z and all t sufficiently close to zero, S(t,y(t)) is strictly smaller than S(t,r) at every other r in that interval.

The branch derivative at zero is −M/F″(z), where M=−3z²(a′(1)+d′(1))+2b′(1)/z³ and F″(z)=2(a(1)+d(1))+12b(1)/z⁵. The implicit function theorem gives the stationary branch. The positive second derivative in r gives its strict minimum. The normalized Hessian also strictly decreases when the normalized mean deficit is reduced to its feasible boundary value at a fixed positive half-gap near this point.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/BoundaryDepthOptimization.radial_stationary_branch`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CubicDepthInfima](CubicDepthInfima.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap](FixedCapWeakGap.md)
