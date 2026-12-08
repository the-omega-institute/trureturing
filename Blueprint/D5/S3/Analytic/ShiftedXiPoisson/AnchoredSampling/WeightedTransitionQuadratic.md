# The scale-one optimum leaves the outer endpoint quadratically below the anchor tolerance

## Abstract

Quadratic onset of the weighted outer-depth deficit

**Theorem 1.1 (The positive quadratic coefficient of the outer-depth deficit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_outer_quadratic_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_outer_quadratic_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive anchor and inner tolerances α and β. Set the outer tolerance to γ = α − δ with 0 ≤ δ ≤ α. Let (xδ, vδ) be the scale-one optimizer of the three-reading inverse cost and write A₀ = (α + β)(1 + √(1 − x₀))/(2x₀²) − α/(4x₀). Then C = (1 − x₀)/(4A₀ + α(2 − x₀)) is positive. As δ tends to zero from above, √(1 − vδ)/δ tends to C and (1 − vδ)/δ² tends to C².

The positive inner tolerance gives a common lower bound on the inverse cost that diverges when the inner depth vanishes or the sampling depths collide. Comparing with the baseline design therefore confines the optimizers to one compact subset of the admissible triangle. On this set the cost varies uniformly with δ, so uniqueness forces convergence to the baseline optimum.

For δ > 0 the optimal outer depth is interior. At fixed inner depth, the cost is rational in q = √(1 − vδ). Its stationarity equation equates q times a continuous factor with δ times another continuous factor. At the baseline optimum these factors are (4A₀ + α(2 − x₀))/2 and (1 − x₀)/2. Their ratio gives the root limit, and squaring gives the depth limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_outer_quadratic_gap`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
