# Positive anchor and outer tolerances

## Abstract

Weighted sampling with exact inner readings

**Theorem 1.1 (Unique design and outer-depth cap at zero inner tolerance).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_zero_inner_transition`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_zero_inner_transition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the anchor and outer tolerances α and γ be positive and set the inner tolerance β to zero. At each scale 0 < t ≤ 1 the original weighted cost has a unique minimizing design (xₜ,vₜ) over 0 < xₜ < vₜ ≤ 1. Its physical outer depth is t vₜ = min(t,v₁), where v₁ = 1 exactly when α ≤ γ.

In transformed depths 0 < a < b ≤ 1 − √(1 − t), the anchor term bounds the normalized cost below by 3α/(4a) and the outer term bounds it below by 3γ/[4(b − a)]. These bounds give a compact set containing all designs below a fixed reference cost. The outer term is strictly log-convex because the affine coordinates b and b − a jointly determine the design. The transformed minimum therefore obeys the same clipping law as in the positive inner-tolerance case.

**Theorem 1.2 (Nonattainment with only anchor uncertainty at shallow scales).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If α > 0 and both reading tolerances are zero, no legal design attains the minimum at any scale 0 < t ≤ 8/9. The transformed outer depth is at most 2/3 on this interval. At each fixed outer depth b in this range, increasing a to (a + b)/2 strictly reduces the anchor cost. The scale bound is sufficient for this nonattainment argument.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_zero_inner_transition`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
