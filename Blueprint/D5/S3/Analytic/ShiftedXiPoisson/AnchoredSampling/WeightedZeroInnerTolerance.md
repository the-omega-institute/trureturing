# Attained and unattained weighted costs

## Abstract

Weighted sampling with exact inner readings

**Theorem 1.1 (Unique design and outer-depth cap at zero inner tolerance).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_zero_inner_transition`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_zero_inner_transition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the anchor and outer tolerances α and γ be positive and set the inner tolerance β to zero. At each scale 0 < t ≤ 1 the original weighted cost has a unique minimizing design (xₜ,vₜ) over 0 < xₜ < vₜ ≤ 1. Its physical outer depth is t vₜ = min(t,v₁), where v₁ is at least one half and equals one exactly when α ≤ γ.

In transformed depths 0 < a < b ≤ 1 − √(1 − t), the anchor term bounds the normalized cost below by 3α/(4a) and the outer term bounds it below by 3γ/[4(b − a)]. These bounds give a compact set containing all designs below a fixed reference cost. The outer term is strictly log-convex because the affine coordinates b and b − a jointly determine the design. The transformed minimum therefore obeys the same clipping law as in the positive inner-tolerance case. At scale one half the radial comparison places the optimum at the outer cap, which supplies the lower bound on v₁.

**Theorem 1.2 (Nonattainment with only anchor uncertainty).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If α > 0 and both reading tolerances are zero, no legal design attains the minimum at any scale 0 < t ≤ 1. At fixed sum a + b, moving the transformed depths toward each other increases their product while keeping them strictly ordered and within the cap. The normalized anchor cost strictly decreases along this move.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_anchor_only_no_minimum`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance.weighted_zero_inner_transition`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition](../AnchoredSamplingWeightedTransition.md)
