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

**Theorem 1.2 (Analytic continuation of the optimum in the signed square-root coordinate).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_optimizer_root_analytic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_optimizer_root_analytic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At scale one, fix positive anchor and inner tolerances α and β and let (xδ, vδ) minimize the original weighted cost for γ = α − δ and 0 ≤ δ ≤ α. There is a real-analytic pair through (x₀, 0) that agrees with (xδ, √(1 − vδ)) for all sufficiently small positive δ.

The admissible gap at the baseline keeps the denominators nonzero near (x₀, 0). The inner stationary equation differentiates the signed cost in x. The outer equation is qD − δN = 0. At δ = 0 the signed cost is even in q, so the two stationary equations have zero cross derivatives. The inner diagonal entry is strictly positive by expanding the baseline cost into positive inverse-power terms. The other diagonal entry is D at the baseline, which is positive by the quadratic transition calculation.

The analytic implicit-function theorem gives a local solution to both equations. Convergence of the actual minimizing pair and local uniqueness identify the positive-δ branch. The extension uses a signed q, while the physical optimum has v = 1 for γ ≥ α.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_optimizer_root_analytic`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic.weighted_outer_quadratic_gap`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths](../AnchoredSamplingOptimizerPaths.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
