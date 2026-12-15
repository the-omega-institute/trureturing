# Quantitative comparison with the tilted contact profile

## Abstract

Finite-scale estimate for active contact

**Theorem 1.1 (Uniform comparison on the active side).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate.active_finite_scale_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate.active_finite_scale_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a radial root, use H=5A, radial coefficient D, positive stationary center k=(3b/(2A))^(1/5), and zero-scale angular separation G. The twice continuously differentiable contact curve W⋆ starts at k. For (t,W) near (0,k) with t>0, the Hessian infimum is attained, and a minimizing sample has upper depth 1 exactly when W≤W⋆(t).

Let W=W⋆(t)−d, with t and d sufficiently small and positive and 0<s≤d. Let ℓ=d/s and E be the two-branch disagreement event at scaled excess s² for any attaining reference. One constant C bounds ℓ |vol(E)/(ts³)−Φ(−ℓ)| by C(t+d+s).

In active depth coordinates, the cap setback makes the normal width scale as s²/d. The local energy, mixed Hessian entry and angular separation have uniform linear error estimates on the bounded contributing depth set. Outside a thin energy band, the exact angular widths give the integrated error. The band has measure linear in its thickness because the normal energy derivative is bounded below after the shear that completes the square.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveRate.active_finite_scale_comparison`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit](ContactBranchActiveLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreementCoefficient](ContactBranchDisagreementCoefficient.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit](ContactBranchJointLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile](ContactBranchUniformProfile.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature](ContactCapCurvature.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCurve](ContactCurve.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveQuintic](ContactProfileActiveQuintic.md)
