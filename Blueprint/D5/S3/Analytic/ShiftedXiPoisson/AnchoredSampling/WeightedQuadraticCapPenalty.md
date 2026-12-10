# Quadratic offsets at the weighted transition

## Abstract

The fourth-order cost of a moving cap

**Theorem 1.1 (Fourth-order penalty on a quadratic cap offset).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty.weighted_quartic_moving_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty.weighted_quartic_moving_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive anchor and inner tolerances α and β. For every 0 < t ≤ 1 and δ ≤ α, choose a minimizing design (x,v) for the original weighted cost at outer tolerance γ = α − δ over 0 < x < v ≤ 1, and write mₜ(δ) for its value. Let x₀ be the inner depth at (t,δ) = (1,0), set s = 1 − x₀ and D = 4A(x₀) + α(2 − x₀), where A is the scale-one inner cost term. Put C = s/D and K = (4 − x₀)D/s². Put E = 2s(2s + 1)/D². For any fixed real offset λ set r(δ) = Cδ + λδ² and t(δ) = 1 − r(δ)². As δ tends to zero from above, the quotient [m at scale t(δ), divided by t(δ)³, minus m₁(δ)]/δ⁴ tends to (K/2) max(λ − E,0)².

The scaled cost is the reduced scale-one cost at the clipped outer root. If q is the unit-scale outer root, the shift of that root is d = max(r − q,0). The positive second-order coefficient of q gives d/δ² → max(λ − E,0). The reduced cost is stationary at q for small positive δ. Its baseline quadratic coefficient is K/2, so the stationary-slice remainder is o(d²), including where d is zero. At λ = E the fourth-order limit is zero. Eventual clipping there requires a sharper comparison of the two roots.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty.weighted_quartic_moving_cap`
- Dependency: [D5/S3/Analytic/Asymptotics/StationarySliceTaylor](../../Asymptotics/StationarySliceTaylor.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty](WeightedMovingScalePenalty.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder](WeightedOuterRootSecondOrder.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic](WeightedTransitionAnalytic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature](WeightedTransitionInnerCurvature.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic](WeightedTransitionQuadratic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
