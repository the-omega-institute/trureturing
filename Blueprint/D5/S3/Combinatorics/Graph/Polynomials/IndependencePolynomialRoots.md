# Greatest real roots under induced deletion

## Abstract

A nonempty induced domain has a greatest real independence root in [−1, 0). Every subdomain has positive evaluation to the right of this root through zero and nonnegative evaluation on the closed interval. Induced deletion weakly increases the evaluation there.

**Theorem 1.1 (Greatest real roots under induced deletion).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots.exists_greatest_independence_root`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots.exists_greatest_independence_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty induced domain has a greatest real independence root in [−1, 0). Every subdomain has positive evaluation to the right of this root through zero and nonnegative evaluation on the closed interval. Induced deletion weakly increases the evaluation there.

The common finite root bound and the induced deletion inequality feed the upper symmetrization. The single-graph bound is used by terminalArm_transfer and the chained tree comparisons. The subgraph-family version is used by connected_le_path_of_tree_steps.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots.exists_greatest_independence_root`
- Dependency: [D5/S3/StatisticalMechanics/HardCore/IndependentPartitionDeletion](../../../StatisticalMechanics/HardCore/IndependentPartitionDeletion.md)
