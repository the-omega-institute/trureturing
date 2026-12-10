# The two scale terms in the attained gain

## Abstract

First-order excess of the weighted anchor-share gain

**Theorem 1.1 (First-order excess of the normalized gain).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceFirstOrder.weighted_anchor_share_gain_first_order`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceFirstOrder.weighted_anchor_share_gain_first_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each index n take qₙ, γₙ > 0, 0 < tₙ ≤ 1 and 0 ≤ p₁ₙ < p₂ₙ ≤ 1. Let mᵢₙ be the attained minimum on 0 < x < y ≤ 1 at scale tₙ with tolerances (qₙpᵢₙ, qₙ(1 − pᵢₙ), γₙ). Write Gₙ = (m₁ₙ − m₂ₙ)/(qₙ(p₂ₙ − p₁ₙ)), ηₙ = (qₙ/γₙ)^(1/3) and dₙ = 2^(1/3)ηₙ. If ηₙ and tₙ tend to zero, (Gₙ − 8)/(8dₙ + 2tₙ/dₙ) tends to one. The share gap may tend to zero, and tₙ/ηₙ may be unbounded.

At either minimizer, the expansion gives y = 1 eventually and x/d → 1. Rationalizing the outer factor splits the discount excess into x times a coefficient tending to 8 and t/x times a coefficient tending to 2. After normalization the two terms form a weighted mean whose factors both tend to one. The exact differences at the two minimizing designs bound the attained gain on both sides.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceFirstOrder.weighted_anchor_share_gain_first_order`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp](WeightedToleranceNearSharp.md)
