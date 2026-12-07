# Irreducible Finite-Field Action

## Abstract

The minimal residue degree gives the required irreducible action.

**Theorem 1.1 (Existence of the lifted action).**

Lean statement: `D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct primes p and q, p is nonzero modulo q, so f = ord_q(p) is positive. A scalar of order q generates the field of degree f, since any intermediate field containing it has degree divisible by f. Its action is irreducible. For every positive k the lifted matrix reduces to multiplication by a nonidentity scalar. The local reduction map then makes the lifted matrix minus the identity invertible.

## References

- Truth anchor: `D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction.exists_layer_action`
- Dependency: [D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift](MatrixLift.md)
