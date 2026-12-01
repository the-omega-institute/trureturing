# Irreducible Finite-Field Action

## Abstract

The minimal residue degree gives the required irreducible action.

**Theorem 1.1 (Existence of the lifted action).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A scalar of order q generates the field of degree ord_q(p), since any intermediate field containing it has degree divisible by ord_q(p). Its action is irreducible. After lifting the corresponding matrix, its residue is multiplication by a nonidentity scalar. Localness then makes the lifted matrix minus the identity invertible.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action`
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift](MatrixLift.md)
