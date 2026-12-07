# The path bound from spanning trees and terminal-arm transfers

## Abstract

For a connected finite graph, a sequence of tree steps reaching a path and increasing evaluation on each source root interval yields the path comparison throughout the original graph’s closed greatest-root interval.

**Theorem 1.1 (The path bound from spanning trees and terminal-arm transfers).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound.connected_le_path_of_tree_steps`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound.connected_le_path_of_tree_steps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a connected finite graph, a sequence of tree steps reaching a path and increasing evaluation on each source root interval yields the path comparison throughout the original graph’s closed greatest-root interval.

The proof uses edge addition to compare the spanning tree with the graph. The scalar arm identity, the two deletion factorizations and their sign bounds are used by terminalArm_transfer. The main comparison is applied in beaton_cameron with RootedM1.reaches_path and terminalArm_transfer.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound.connected_le_path_of_tree_steps`
- Dependency: [D5/S3/Combinatorics/Graph/LinearForests/TwoPathConcentration](../LinearForests/TwoPathConcentration.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots](IndependencePolynomialRoots.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/PendantArmDeletion](PendantArmDeletion.md)
