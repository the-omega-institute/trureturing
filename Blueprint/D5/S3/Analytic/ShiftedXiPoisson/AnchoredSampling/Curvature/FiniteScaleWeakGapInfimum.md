# Finite-scale weak-gap curvature across the radial threshold

## Abstract

Uniform relative bounds for the weak-gap infimum

**Theorem 1.1 (Finite-scale error for the normalized Hessian infimum).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum.finite_scale_weak_gap_infimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum.finite_scale_weak_gap_infimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be the real root of the anchor cubic. Let Q be the infimum of the normalized directional Hessian at cap 0<c<1 over 0<u<v≤1 and Euclidean unit directions. Use weights (1,t⁵s,t⁵(1−s)) for t>0 and s∈[0,1]. Put z=min(1,ρ/c), W=(1−ρ/c)/t and L=|c−ρ|+t. For the threshold coefficients A,b,D, let P(W) be the infimum over y>0 of Ay²+b/y³+D((y−W)₊²−(−W)₊²). There exist C≥0 and η>0 such that for L<η, P(W)>0 and |(Q−diagonalCurvature(c,z))/(t²P(W))−1|≤CL.

A fixed scalar trial bounds t²P(W) by a constant times L². A competing sample below this value has small anchor excess because the weighted gap contributions are nonnegative. Uniform anchor localization admits it to the local estimate, which controls the squares of the half-gap and the displacement of the mean from z. Their square roots bound the depth deficit by a constant times L. The constrained radial term dominates the scalar profile term at the same half-gap. Taking the infimum gives the lower comparison, and the feasible optimal-profile trial gives the upper comparison.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum.finite_scale_weak_gap_infimum`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization](FiniteScaleWeakGapLocalization.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeightedComparison](FiniteScaleWeightedComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial](FixedCapAnchorRadial.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap](ProfileHalfGap.md)
