# Scaled depths below the radial threshold

## Abstract

Locate near-minimizing Hessian samples below the radial threshold

**Theorem 1.1 (Boundary half-gap and mean deficit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalSampleLocalization.subcritical_near_minimizers_localize`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalSampleLocalization.subcritical_near_minimizers_localize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ solve the anchor radial equation. As ε tends to zero from above, let the cap c(ε) tend to ρ and eventually lie below it. Put δ=ρ/c−1 and assume ε/δ⁵ tends to zero. Use anchor weight 1 and gap weights εs and ε(1−s), with s eventually in [0,1].

Take any eventually feasible path with depths 0<u<v≤1 and a Euclidean unit direction. Denote its normalized directional Hessian by H and the infimum over the same feasible set by Q. Write ℓ=(ε/δ)^(1/4). If (H−Q)/(δℓ) tends to zero, then (v−u)/(2ℓ) and (1−(u+v)/2)/ℓ both tend to (3b/(2D))^(1/4), where b is the inverse-cube coefficient and 2D is the slope A in the linked joint below-threshold value law.

The radial secant bounds the mean deficit before feasibility bounds that deficit below by the half-gap. On the scale δℓ the resulting comparison keeps a positive multiple of the difference between these two rescaled coordinates. The inverse-cube gap penalty and the linear profile identify the limiting half-gap. The remaining radial term makes the two coordinates converge to the same value.

This gives qualitative localization on the below-threshold scale. The upper depth has deficit o(ℓ), and the lower depth has deficit asymptotic to twice the limiting half-gap times ℓ.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalSampleLocalization.subcritical_near_minimizers_localize`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalJointWeakGap](SubcriticalJointWeakGap.md)
