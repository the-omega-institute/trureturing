# Invariant Prime-Power Layers

## Abstract

An irreducible residue action forces a subgroup to be a full layer.

**Theorem 1.1 (Classification by layers).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.invariant_eq_layer`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.invariant_eq_layer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pull an invariant subgroup back by multiplication by the deepest possible power of p. Its residue image is invariant. A zero image would put the subgroup one layer deeper. A full image allows successive lifting until the modulus kills the remainder.

**Theorem 1.2 (Layer cardinality).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.card_layer`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.card_layer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The p^j layer is the product of f copies of the scalar p^j layer in ZMod (p^k). In each coordinate, the additive generator p^j has order p^(k-j).

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.card_layer`
- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/PrimePowerLayers.invariant_eq_layer`
