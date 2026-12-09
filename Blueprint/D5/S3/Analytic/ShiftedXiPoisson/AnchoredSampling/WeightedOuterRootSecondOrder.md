# The clipping threshold near its tangent

## Abstract

Second-order displacement of the scale-one outer root

**Theorem 1.1 (Positive second-order coefficient of the outer root).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder.weighted_outer_root_second_order`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder.weighted_outer_root_second_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive tolerances α and β. For each δ in [0, α], select a minimizer (x(δ), v(δ)) of the original weighted inverse cost at scale one and outer tolerance γ = α − δ, over 0 < x < v ≤ 1. Let x₀ = x(0), s = 1 − x₀ and D = 4A(x₀) + α(2 − x₀), where A is the scale-one inner cost term. Set C = s/D and q(δ) = √(1 − v(δ)). As δ tends to zero from above, (q(δ) − Cδ)/δ² tends to E = 2s(2s + 1)/D², and E is strictly positive.

The exact outer stationarity equation writes q(δ)/δ as a quotient along the analytic optimizer. At the threshold its denominator is D/2. The inner stationarity equation gives s A′(x₀) = −A(x₀) − α/4, so the terms proportional to the derivative of the inner depth cancel in the quotient rule. The remaining derivative is E.

The exact clipping criterion compares r = √(1 − t) to q(δ). Along r = Cδ + λδ², a fixed λ < E gives a slack cap for sufficiently small positive δ, and a fixed λ > E gives strictly active clipping. At λ = E the quotient limit leaves the comparison undecided.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder.weighted_outer_root_second_order`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic](WeightedTransitionAnalytic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature](WeightedTransitionInnerCurvature.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity](WeightedTransitionOuterRegularity.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic](WeightedTransitionQuadratic.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
