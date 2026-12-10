# Matching stationary slopes give a continuously differentiable optimal inner depth

## Abstract

The optimal inner depth across the weighted endpoint

**Theorem 1.1 (The optimal inner depth is continuously differentiable across the threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold.weighted_inner_threshold_contDiff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold.weighted_inner_threshold_contDiff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At scale one, fix positive anchor and inner tolerances α and β. For γ = α − δ ≥ 0, let xδ be the inner depth of an actual minimum over 0 < x < v ≤ 1. Let Hxx be the second inner derivative of the baseline cost at (x₀, 1). The inner depth is continuously differentiable near δ = 0 with derivative 3 / ((1 − x₀)² Hxx) > 0 at zero.

For δ ≤ 0 the endpoint criterion fixes v = 1. The endpoint cost subtracts δ(4 − x)/(1 − x) from the baseline cost. Its inner derivative is strictly increasing on (0, 1). The local implicit stationary point therefore agrees with the actual minimum. For δ > 0 the optimizer follows the analytic branch in the signed outer-root coordinates.

At equal tolerances, the inner stationary equation has parameter derivative −3/(1 − x₀)² and inner derivative Hxx > 0. Its outer-root derivative vanishes by evenness. Differentiating along both branches gives the same first derivative, so the inner depth is C¹ across zero.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold.weighted_inner_threshold_contDiff`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic](WeightedTransitionAnalytic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic](WeightedTransitionQuadratic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths](../AnchoredSamplingOptimizerPaths.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
