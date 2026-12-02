# Normal Coordinates in the Split Extension

## Abstract

The fixed-point-free action splits normal subgroup coordinates.

**Theorem 1.1 (Independent coordinates).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A commutator with a fixed-point-free acting element isolates a displacement in the first factor. Finiteness makes the displacement bijective on the intersection with that factor. This recovers the first coordinate. The remaining two coordinates split by coprimality.

**Theorem 1.2 (Normality from coordinates).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_of_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_of_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The conjugation formula preserves central and acting coordinates. Normality follows from invariance of the first coordinate and containment of the displacements from the chosen acting subgroup.

**Theorem 1.3 (Order of a subgroup in coordinates).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.card_of_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.card_of_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three coordinate membership conditions give a bijection with the product of the three subgroup types.

**Theorem 1.4 (Recovery of the exponents).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.recover_exponents`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.recover_exponents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The p and q valuations recover the p exponent and the q exponent. The remainder modulo f recovers the central p exponent, and the remaining multiple of f recovers the layer index.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.card_of_coordinates`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_coordinates`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_of_coordinates`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.recover_exponents`
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct](CoprimeProduct.md)
