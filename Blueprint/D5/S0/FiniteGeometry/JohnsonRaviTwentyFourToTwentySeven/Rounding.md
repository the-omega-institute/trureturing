# Directional losses in coset rounding

## Abstract

Directional losses in coset rounding

**Theorem 1.1 (Loss splits over the two rounding errors).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.loss_eq_loss_sdiff_add_loss_sdiff`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.loss_eq_loss_sdiff_add_loss_sdiff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the rounded set is invariant under the shift, lost points are accounted for by the sites added outside or removed inside the rounded set. The loss from removed sites uses the reversed shift, whose overlap is equal.

**Theorem 1.2 (Small loss forces the rounded set to be invariant).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A union of full subgroup cosets has directional losses divisible by the size of the subgroup. The change in loss is bounded by the size of the symmetric difference. A strict bound below one full coset forces the rounded loss to vanish.

**Theorem 1.3 (Cardinality of a union of cosets).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.card_dvd_of_stabilized`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.card_dvd_of_stabilized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Invariance under the subgroup makes the set a union of its cosets. Each coset has the cardinality of the subgroup, which therefore divides the size of the set.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.card_dvd_of_stabilized`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.loss_eq_loss_sdiff_add_loss_sdiff`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding.loss_eq_zero_of_loss_add_card_symmDiff_lt`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry](../JohnsonRaviTwentyLocalGeometry.md)
