# The single-root directed matrix-tree formula

## Abstract

A principal out-Laplacian cofactor counts spanning in-arborescences.

**Theorem 1.1 (Rooted trees from a principal cofactor).**

Lean statement: `D5/S3/Combinatorics/Graph/Eulerian/InwardArborescence.inward_card_fin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/InwardArborescence.inward_card_fin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Amitai Zernik (2013). *Taylor expansion proof of the matrix tree theorem — part II*. URL: <https://arxiv.org/abs/1308.2160v1>.

*Commentary.*

Let E be a decidable arc relation on Fin N and let r be a vertex. Let L be a rational matrix with zero column sums, whose off-diagonal entry at (i,j) is −1 when j points to i and 0 otherwise. The determinant obtained by deleting row and column r equals the number of spanning in-arborescences of E rooted at r. In the tree carrier the parent precedes the child, so the directed arc goes from the second coordinate to the first.

Apply the all-minors formula to −L with both root sets equal to {r}. The matching on one root has sign one and the cofactor sign cancels the determinant sign from −L. The weight of a rooted forest is one exactly when every edge follows the arcs of E. Filtering the forest sum by that condition gives the cardinality of the inward trees.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/InwardArborescence.inward_card_fin`
- Dependency: [D5/S3/Combinatorics/Graph/DirectedAllMinorsMatrixTree](../DirectedAllMinorsMatrixTree.md)
