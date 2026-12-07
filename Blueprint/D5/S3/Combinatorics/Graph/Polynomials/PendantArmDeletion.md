# Root deletion and the two pendant paths

## Abstract

For two pendant arms, deleting the common root reduces the decomposition to the arm paths and the induced core. The grafted graph induced on the pre-move core equals the original graph induced on that core.

**Theorem 1.1 (Grafting preserves the induced core).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion.graft_induce_core`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion.graft_induce_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For hb : 1 ≤ b and root r, the graph grafted from T and the path Y.path (Fin.last b), induced on core X Y, equals T induced on core X Y.

The moved deletion isomorphisms keep the same cores after transferring the shorter arm’s tip. The singleton case uses an empty path for the disappearing short arm. All four decompositions are used by terminalArm_transfer to instantiate independenceEval_arm_move.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion.graft_induce_core`
- Dependency: [D5/S3/StatisticalMechanics/HardCore/IndependentPartitionDeletion](../../../StatisticalMechanics/HardCore/IndependentPartitionDeletion.md)
