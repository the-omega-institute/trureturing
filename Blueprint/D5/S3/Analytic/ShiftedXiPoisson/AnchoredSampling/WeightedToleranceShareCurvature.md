# Exact share curvature and its zero set

## Abstract

Curvature of the attained weighted cost in the anchor share

**Theorem 1.1 (The attained value has an exact second derivative in the interior share).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature.weighted_anchor_share_curvature`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature.weighted_anchor_share_curvature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix gamma > 0, 0 < eta <= 1 and 0 < t <= 1, and put q = gamma eta^3. At each share p in (0, 1), choose a minimizing legal pair (x(p), y(p)) of the original inverse cost with weights (qp, q(1 - p), gamma). Write m for its value. The minimum is attained with y(p) = 1. Put b = 1 - sqrt(1 - t), a(p) = 1 - sqrt(1 - t x(p)), and D(u) = discount(t, u(2 - u)/t). Write F(p, u) for t^3 times the transformed cost at depths (u, b) with the same weights. At each interior share, 0 < a(p) < b and m(p) = F(p, a(p)), which equals the original endpoint value at inner ratio a(p)(2 - a(p))/t.

At every such share H = F_aa(p, a(p)) is positive. The first derivative is m'(p) = -q D(a(p)), and the second derivative is m''(p) = -q^2 D'(a(p))^2 / H. It vanishes exactly when eta^3 threshold(criticalParameter(t)) = 1.

Set v = 1 - u, c = 1 - b and K = b^2(2 - b). The unit-weight outer summand has second depth derivative 2(3 + c^2)(3v^2 + c^2)/(K(v^2 - c^2)^3), which is positive on 0 < u < b <= 1. The remaining weighted terms together have nonnegative second derivative by convexity. The positive Hessian gives a local stationary branch, and uniqueness of the stationary depth identifies that branch with the chosen minimizers. The same-design share difference gives the share derivative of the value and the response of the depth. At zero curvature the discount slope vanishes, so the same depth is stationary at share one. The saturation phase law classifies precisely when these two minimizing depths coincide.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature.weighted_anchor_share_curvature`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover](WeightedToleranceCrossover.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation](WeightedToleranceSaturation.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
