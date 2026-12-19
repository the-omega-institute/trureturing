# Relative error of the radial term

## Abstract

Finite-scale radial comparison across the moving cap

**Theorem 1.1 (A linear relative error for the centered radial term).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleRadialComparison.finite_scale_radial_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleRadialComparison.finite_scale_radial_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ in (0,1) be the anchor radial root. For 0<c<1 and 0<m≤1, set d=ρ/c, z=min(1,d), and R=(m−d)²−(z−d)²≥0. Let D=ρ(76−106ρ+72ρ²)/(4(1−ρ)²). Near (c,m)=(ρ,1), the difference of diagonal curvatures at m and z differs from DR by at most C(|c−ρ|+1−m)R for a constant C.

The radial derivative factors into x−d and a smooth coefficient. Cauchy’s mean value theorem compares the difference of curvatures to the difference of centered squares directly. A Lipschitz bound on the common coefficient gives the linear error estimate.

The estimate applies on both sides of the cap threshold and also when the sample mean equals z. It controls the radial part of the finite-scale Hessian comparison. The gap and direction terms and the recovery comparison for the infimum need their own bounds.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleRadialComparison.finite_scale_radial_comparison`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapAnchorRadial](FixedCapAnchorRadial.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalJointWeakGap](SubcriticalJointWeakGap.md)
