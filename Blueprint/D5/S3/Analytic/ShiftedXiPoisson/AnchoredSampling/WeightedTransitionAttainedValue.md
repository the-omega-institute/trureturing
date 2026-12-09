# The attained weighted cost has unequal one-sided second derivatives

## Abstract

One-sided curvature of the optimal weighted cost

**Theorem 1.1 (Exact first derivative and one-sided curvatures of the attained cost).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAttainedValue.weighted_attained_value_curvature`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAttainedValue.weighted_attained_value_curvature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive anchor and inner tolerances α and β at scale one. With δ = α − γ, let m(δ) be the original weighted cost of a design that minimizes over 0 < x < v ≤ 1 for δ in a neighborhood of zero. The weighted outer endpoint criterion provides a minimizer at unit scale whenever δ ≤ α. Write x₀ for the baseline inner depth, s = 1 − x₀, and D = 4A(x₀) + α(2 − x₀), where A is the scale-one inner cost term. Let H be the second derivative in the inner depth at the baseline with the outer depth fixed at one. The attained cost is continuously differentiable near zero and m′(0) = −(4 − x₀)/s. The derivative m′ has left derivative −9/(s⁴H) and right derivative −9/(s⁴H) − (4 − x₀)/D at zero. The right derivative is strictly smaller than the left, and both are negative. Thus the attained cost has no two-sided second derivative at zero.

Along each analytic branch, freeze its current design while varying the tolerance. The frozen-design cost touches the attained cost from above, so their first derivatives agree. This reduces differentiation to the partial parameter slope of the signed cost. The two branches share the inner-depth slope 3/(s²H). The right branch also has signed-root slope C = s/D, which contributes −(4 − x₀)/D to the right curvature.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAttainedValue.weighted_attained_value_curvature`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic](WeightedTransitionAnalytic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold](WeightedTransitionInnerThreshold.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity](WeightedTransitionOuterRegularity.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic](WeightedTransitionQuadratic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
