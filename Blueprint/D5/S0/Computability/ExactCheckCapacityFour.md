# Four-round exact-check capacity and twisted optimizers

## Abstract

ExactCheckCapacityFour

**Theorem 1.1 (Sharp four-data-round capacity twenty-five).**

Lean statement: `D5/S0/Computability/ExactCheckCapacityFour.capacity_four`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/ExactCheckCapacityFour.capacity_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The existing public three-round capacity ten bounds each of five projected pattern fibres. Every row belongs to exactly two fibres, giving at most twenty-five rows. Concatenating two five-row blocks attains the bound in the fixed-action exact-check model with two closing pass-bit rounds.

**Theorem 1.2 (A twisted twenty-five-row optimizer).**

Lean statement: `D5/S0/Computability/ExactCheckCapacityFour.capacity_four_nonproduct`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/ExactCheckCapacityFour.capacity_four_nonproduct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit valid injective family of twenty-five rows has projection-cardinality product unequal to twenty-five for every two-pair partition of the four coordinates. Hence none of those partitions gives a Cartesian-product factorization.

**Theorem 1.3 (Five first-coordinate fibres saturate).**

Lean statement: `D5/S0/Computability/ExactCheckCapacityFour.capacity_four_first_pattern_saturation`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/ExactCheckCapacityFour.capacity_four_first_pattern_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In every compatible twenty-five-row family all five first-coordinate common-pattern fibres have exactly ten rows.

## References

- Truth anchor: `D5/S0/Computability/ExactCheckCapacityFour.capacity_four`
- Truth anchor: `D5/S0/Computability/ExactCheckCapacityFour.capacity_four_first_pattern_saturation`
- Truth anchor: `D5/S0/Computability/ExactCheckCapacityFour.capacity_four_nonproduct`
- Dependency: [D5/S0/Computability/ExactCheckCapacity](ExactCheckCapacity.md)
