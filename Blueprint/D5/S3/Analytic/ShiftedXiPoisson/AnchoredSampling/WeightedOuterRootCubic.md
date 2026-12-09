# Strict slack on the equality path

## Abstract

The cubic displacement on the quadratic cap threshold

**Theorem 1.1 (Positive cubic coefficient of the scale-one outer root).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.weighted_outer_root_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.weighted_outer_root_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive tolerances α and β. For each δ ≤ α, select a minimizer (x(δ), v(δ)) of the original weighted cost at scale one with outer tolerance α − δ over the ratios 0 < x < v ≤ 1. Write x₀ = x(0), s = 1 − x₀, D = 4A(x₀) + α(2 − x₀), C = s/D and E = 2s(2s + 1)/D². Here A is the scale-one inner cost term. If q(δ) = √(1 − v(δ)) and a = x′(0), then as δ decreases to zero, (q(δ) − Cδ − Eδ²)/δ³ tends to the strictly positive number (2/D)[(2s + 1)E + (3s + 1/2 − αsC)C² + aC/(2s)].

On the analytic optimizer branch the outer stationarity equation has the form qD₀ = δN₀. Expand N₀ and D₀ to degree two. The baseline identity s A′(x₀) = −A(x₀) − α/4 cancels the second derivative of the inner depth in the residual N₀ − (C + Eδ)D₀. The inner threshold slope and curvature give A″(x₀)a = 1/(2s). Since D₀ tends to D/2, the quadratic residual gives the cubic root coefficient.

**Theorem 1.2 (The quadratic threshold cap is eventually slack).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.weighted_quadratic_threshold_slack`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.weighted_quadratic_threshold_slack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive tolerances α and β. At each scale u in (0, 1] and each δ ≤ α, select a minimizer (xᵤ(δ), vᵤ(δ)) of the original weighted cost with outer tolerance α − δ over 0 < x < v ≤ 1. Write mᵤ(δ) for the attained cost. Use the coefficients C and E above with baseline x₀ = x₁(0), and set r = Cδ + Eδ² and t = 1 − r². For all sufficiently small positive δ, t lies in (0, 1], v₁(δ) < t, and t vₜ(δ) = v₁(δ). The costs satisfy mₜ(δ)/t³ = m₁(δ).

The positive cubic displacement places the scale-one root strictly above r. The exact cap law then retains that root. Both optimizations use the same stationary inner slice at that root, which gives the equality of normalized costs.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.weighted_outer_root_cubic`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic.weighted_quadratic_threshold_slack`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty](WeightedMovingScalePenalty.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder](WeightedOuterRootSecondOrder.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold](WeightedTransitionInnerThreshold.md)
