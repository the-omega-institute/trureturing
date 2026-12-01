# The Prime-Power Semidirect Product

## Abstract

A cyclic group acts on an abelian prime-power group with a central cyclic factor.

**Theorem 1.1 (Classification of the normal subgroups).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.classify_normal`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.classify_normal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every normal subgroup has a p-layer and one subgroup from each cyclic factor. If its projection onto the acting group is surjective, the displacement of a lift of the generator fills the first factor.

**Theorem 1.2 (Realization of the normal subgroup coordinates).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.normal_coordinates_realized`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.normal_coordinates_realized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A proper subgroup of the cyclic acting group lies in the order-q action kernel. When the acting coordinate is the entire group, the chosen first coordinate is the entire p-layer. Both choices satisfy the conjugation criterion.

**Theorem 1.3 (Property D in the split extension).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.extension_propertyD`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.extension_propertyD` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sizes of the independent coordinates give the order p^(f(k-i)+t) q^j. Since t is at most r and r is less than f, the order determines i, t, and j. Each cyclic group has a unique subgroup of a given order.

**Theorem 1.4 (Realization with the coprime factor).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.exists_group_of_layer_action`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.exists_group_of_layer_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The order-q action supplies noncommuting elements. Appending a cyclic group of any positive order coprime to the two-prime part preserves property D.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.classify_normal`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.exists_group_of_layer_action`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.extension_propertyD`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.normal_coordinates_realized`
- Dependency: [D5/S3/FiniteGroups/CyclicPrimePowerAction](../CyclicPrimePowerAction.md)
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers](PrimePowerLayers.md)
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction](SplitAction.md)
