# Moving tolerance from the inner reading to the anchor

## Abstract

Allocation of a small tolerance at scale one

**Theorem 1.1 (Scale-one comparison under anchor transfer).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShare.weighted_anchor_transfer_at_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShare.weighted_anchor_transfer_at_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive outer tolerance γ and total tolerance ρ = γη³ with 0 < η ≤ 1/168. At scale one, compare the optimal three-reading design with inner tolerance ρ and anchor tolerance zero to the design with these two tolerances interchanged. For any such pair of optimizers, the inner ratio and the original inverse cost both strictly decrease.

Both optimizers reach the outer endpoint. Transferring the tolerance to the anchor subtracts ρ times a positive function of the inner ratio. The two optimality inequalities compare its values at the two optima. Its strict decrease through inner ratio 1/3, together with the localization of the anchor-only inner ratio, orders the two ratios. A common interior ratio would give two vanishing derivatives. The subtracted function has a nonzero derivative there.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShare.weighted_anchor_transfer_at_one`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedVanishingAnchor](WeightedVanishingAnchor.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter](../AnchoredSamplingWeightedOuter.md)
