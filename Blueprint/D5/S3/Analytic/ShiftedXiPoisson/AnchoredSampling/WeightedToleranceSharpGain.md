# Sharp uniform anchor-share gain

## Abstract

The sharp cost gain of moving weighted tolerance to the anchor

**Theorem 1.1 (Eight times the transferred tolerance is a sharp lower bound).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain.weighted_anchor_share_gain_sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain.weighted_anchor_share_gain_sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take total anchor and inner tolerance q > 0, outer tolerance γ > 0, and scale 0 < t ≤ 1. The original cost with tolerances (qp, q(1−p), γ) attains its minimum at every share p in [0,1]. For p₁ < p₂, the cost at any legal design under p₁ exceeds the attained cost under p₂ by more than 8q(p₂−p₁).

With γ = 1, q = η³, t = η² and 0 < η ≤ 1/32, choose shares 0 and 1. Their attained cost difference divided by q lies between 8 and 8 + 54η, with strict inequality at the lower endpoint. The gain bound is therefore sharp across all legal scales and tolerances.

The physical depth transformation reduces a fixed design to the outer endpoint by rescaling both ratios. A square controls the inner-ratio part of the endpoint discount. Its residual polynomial has positive coefficients in the Bernstein basis on [0,3/4]. The optimizer expansion controls the discount in the joint small-tolerance and small-scale limit.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain.weighted_anchor_share_gain_sharp`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover](WeightedToleranceCrossover.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion](WeightedToleranceExpansion.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
