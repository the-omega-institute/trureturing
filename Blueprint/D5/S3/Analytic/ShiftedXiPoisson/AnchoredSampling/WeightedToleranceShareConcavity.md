# Strict concavity away from the saturation tie

## Abstract

Equality in the share concavity of the attained weighted cost

**Theorem 1.1 (The attained value lies above its share chord).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareConcavity.weighted_anchor_share_chord`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareConcavity.weighted_anchor_share_chord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix 0 < η ≤ 1. There is a scale T in (0, 1], with T < 1 precisely when η is below the saturation tolerance. For positive γ, scale 0 < t ≤ 1, shares 0 ≤ p₁ < p₂ ≤ 1 and weight 0 < a < 1, put p = (1 − a)p₁ + ap₂ and q = γη³. At each of the three shares r, choose any attained minimum m(r) of the original weighted inverse cost with tolerances (qr, q(1 − r), γ) over 0 < x < y ≤ 1. Then (1 − a)m(p₁) + am(p₂) ≤ m(p), with equality precisely when η is at most the saturation tolerance and t = T.

At the mixed-share minimizer, the same-design cost interpolates affinely between the two endpoint costs. The chord gap is the sum of the two nonnegative endpoint cost differences with strictly positive weights. Equality makes that design minimize both endpoint costs. Conversely, at the saturation tie the two endpoint designs have equal inner ratios and outer ratio one. Evaluating the mixed cost at this common design gives equality.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareConcavity.weighted_anchor_share_chord`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover](WeightedToleranceCrossover.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation](WeightedToleranceSaturation.md)
