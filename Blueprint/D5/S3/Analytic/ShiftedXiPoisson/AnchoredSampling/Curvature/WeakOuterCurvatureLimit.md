# The fourth-root curvature law for a weak outer weight

## Abstract

Determine the least curvature and minimizing gap for a weak outer weight

**Theorem 1.1 (The limiting curvature and minimizing gap obey fourth-root laws).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit.weak_outer_curvature_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit.weak_outer_curvature_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the anchor weight α > 0 and set the inner weight to zero. For each positive outer weight γ, the limiting inverse cost G(u,v) = α(u⁻²v⁻¹ + u⁻¹v⁻²) + γ/[v²(v − u)] has a positive minimum L(γ) of its Euclidean unit-direction Hessian on 0 < u < v ≤ 1. Every attaining depth pair lies on v = 1. The optimal convexity modulus m(c) of the physical cost on 0 < a < b ≤ c satisfies c⁵m(c) → L(γ) as c decreases to zero.

Write ε = γ/α and s = ε^(1/4). As ε decreases to zero, (L(αε)/α − 4)/s tends to (40/3)(6/5)^(1/4). For every family of minimizing depths, the ratio (1 − u)/s tends to (6/5)^(1/4).

At fixed positive weights, the anchor and outer Hessian bounds exclude approach to u = 0 and u = v, respectively. Joint continuity on the resulting compact set and the Hessian criterion give the physical limit. The limiting Hessian scales by v⁻⁵, so the minimum lies on v = 1.

In the weak-weight limit, the two directional bounds apply at the same depth and in the same direction. They confine r = (1 − u)/s to a fixed positive interval. In coordinates parallel and perpendicular to (1, −1), the normalized trial value is 10r + 4/r³ with an error bounded by a constant times s. Completing a square bounds the improvement from rotating the direction at the same order. The scalar profile has a unique minimum at (6/5)^(1/4), with a quadratic lower bound for the excess on the interval.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit.weak_outer_curvature_limit`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit](PureAnchorCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit](PureOuterCurvatureLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit](WeightedCappedLimit.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../../AnchoredSamplingWeightedTransition.md)
