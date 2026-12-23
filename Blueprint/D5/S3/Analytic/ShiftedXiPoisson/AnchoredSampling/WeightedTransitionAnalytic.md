# The signed square-root coordinate is analytic across the weighted endpoint

## Abstract

Analytic continuation of the weighted optimizer

**Theorem 1.1 (Analytic continuation of the optimum in the signed square-root coordinate).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic.weighted_optimizer_root_analytic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic.weighted_optimizer_root_analytic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At scale one, fix positive anchor and inner tolerances α and β and let (xδ, vδ) minimize the original weighted cost over 0 < xδ < vδ ≤ 1, with γ = α − δ and 0 ≤ δ ≤ α. There is a real-analytic pair through (x₀, 0) that agrees with (xδ, √(1 − vδ)) for all sufficiently small positive δ.

The admissible gap at the baseline keeps the denominators nonzero near (x₀, 0). The inner stationary equation differentiates the signed cost in x. The outer equation is qD − δN = 0. At δ = 0 the signed cost is even in q, so the inner equation has zero q derivative. Along δ = q = 0 the outer equation is identically zero and its x derivative vanishes. The inner diagonal entry is strictly positive by expanding the baseline cost into positive inverse-power terms. The other diagonal entry is D at the baseline, which is positive by the quadratic transition calculation.

The analytic implicit-function theorem gives a local solution to both equations. Convergence of the actual minimizing pair and local uniqueness identify the positive-δ branch. The extension uses a signed q, while the physical optimum has v = 1 for γ ≥ α.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic.weighted_optimizer_root_analytic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic](WeightedTransitionQuadratic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths](../AnchoredSamplingOptimizerPaths.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
