# Scaled depth localization at a finite cap offset

## Abstract

Locate the depths of near-minimizing Hessian samples

**Theorem 1.1 (Finite-offset localization of the half-gap and mean).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization.finite_offset_near_minimizers_localize`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization.finite_offset_near_minimizers_localize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be a root of the anchor radial numerator and let (1−ρ/c(t))/t tend to a finite w as t decreases to zero. Use anchor weight 1 and gap weights t⁵s(t) and t⁵(1−s(t)), with s(t) eventually in [0,1]. Let H be the weighted line Hessian and Q its infimum over the capped, ordered depths and unit directions.

Take any eventually feasible sample p(t) with ordered depths u(t), v(t) whose excess (H(t,p(t))−Q(t))/t² tends to zero. Its scaled half-gap y(t)=(v(t)−u(t))/(2t) tends to the unique positive optimizer z(w) of the centered scalar profile. Its scaled mean deficit r(t)=(1−(u(t)+v(t))/2)/t tends to max(w,z(w)). The coefficients A, b and D are evaluated at cap ρ and depth 1 as in the finite-offset value law.

The finite-offset value law fixes the limiting scaled sample value. The pure anchor lower bound and nonnegative penalties first localize the unscaled depths. The pointwise lower estimate then bounds y and r from above and keeps y positive uniformly, using the inverse-cube term. These bounds control the errors from replacing the coefficients by their limits. The scalar quadratic gap and the squared distance to the radial projection onto [y,∞) force both scaled limits.

The convergence is qualitative for every finite offset, including w=z(w), where the radial constraint changes activity. Uniform rates and infinite offsets require further estimates.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization.finite_offset_near_minimizers_localize`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap](MovingCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap](ProfileHalfGap.md)
