# Moving-cap weak-gap curvature above the radial threshold

## Abstract

Find the curvature limit when the radial minimizer admits the optimal half-gap

**Theorem 1.1 (Interior curvature for caps approaching the radial threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap.saturated_moving_cap_weak_gap_asymptotic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap.saturated_moving_cap_weak_gap_asymptotic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be the unique root of 40 − 76ρ + 53ρ² − 24ρ³ = 0. As t decreases to zero, suppose c(t) tends to ρ. Use unit anchor weight and gap weights t⁵s(t) and t⁵(1−s(t)) with s eventually in [0,1]. Let Q be the infimum of the normalized directional Hessian over 0 < u < v ≤ 1 and Euclidean unit directions.

Set A = (30ρ² − 33ρ + 36)/(1−ρ), b = (ρ² − 2ρ + 4)/(4(2−ρ)(1−ρ)), and k = (3b/(2A))^(1/5). Assume that for every r < k the offset W(t) = (1−ρ/c(t))/t is eventually greater than r. Then the curvature excess above q_c(ρ/c), divided by t², tends to (5/3)Ak². This is the minimum of Ay² + b/y³ over y > 0.

Localization at the radial collision gives the quadratic lower estimate in the half-gap. The diagonal radial excess is nonnegative, and the regularized gap Hessians share their limiting coefficient. For recovery take half-gap tk and mean 1−t max(k,W(t)) in the anti-diagonal unit direction. The radial displacement in units of t is the positive part of k−W(t), which tends to zero.

The offset condition implies eventual c(t) > ρ. It includes unbounded or oscillating offsets with lower limit at least k, and approach to k from below. Finite offsets below k retain a radial term in the crossover profile. The gap share may vary without a limit and may take either endpoint.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap.saturated_moving_cap_weak_gap_asymptotic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap](FixedCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap](MovingCapWeakGap.md)
