# Sparse positive entries and SPN graphs

## Abstract

SPN decompositions from sparse positive entries and graphs of cycle rank at most two.

The matrices have real entries and finite index types. A matrix supported on a simple graph has zero entries at distinct nonadjacent vertices. An SPN graph requires every such copositive matrix to be SPN. Edges may carry zero entries, and the summands have unrestricted support.

**Theorem 1.1 (Restoring a zero row and column).**

Lean statement: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_zero_row`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_zero_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be symmetric and let row r vanish identically. If the principal block obtained by deleting r is SPN, then A is SPN by extending both summands by zero.

**Theorem 1.2 (Combining principal blocks).**

Lean statement: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_partition`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be symmetric and f a map from its index type to a finite label type. If every principal block on a fiber of f is SPN and all entries between different fibers are nonnegative, then A is SPN. Extend the fiber decompositions by zero and put the cross-fiber entries in the nonnegative summand.

**Theorem 1.3 (At most four positive-entry endpoints).**

Lean statement: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_positive_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_positive_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be copositive and R a finite set of at most four indices. If both endpoints of every strictly positive off-diagonal entry lie in R, then A is SPN. Eliminate an index outside R. A positive diagonal pivot allows scalar Schur elimination of the nonpositive incident row, which creates no positive pair outside R. A zero diagonal forces the incident row to vanish. Induction ends at the order-four SPN theorem.

**Theorem 1.4 (At most two positive unordered pairs).**

Lean statement: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_two_positive_pairs`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_two_positive_pairs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be copositive and E a finite set of at most two unordered pairs containing every pair of distinct indices with a strictly positive entry. Then A is SPN because the union of the pair endpoints has cardinality at most four.

**Theorem 1.5 (Connected support with at most one more edge than vertices).**

Lean statement: `D5/S3/LinearAlgebra/SparsePositiveSpn.of_connected_edge_bound`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SparsePositiveSpn.of_connected_edge_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite connected simple graph G is SPN if its edge count is at most its vertex count plus one. For a copositive matrix supported on G, extend a spanning forest of the graph of negative entries to a spanning tree of G. Positive pairs internal to a negative component lie outside that tree, and G has at most two edges outside the spanning tree. Apply the two-pair result within each negative component and combine the blocks across nonnegative entries.

**Theorem 1.6 (Cycle rank at most two in each component).**

Lean statement: `D5/S3/LinearAlgebra/SparsePositiveSpn.of_component_cycle_rank_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/SparsePositiveSpn.of_component_cycle_rank_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a finite simple graph. If each connected component has at most one more edge than vertices, equivalently cycle rank at most two, then G is SPN. Apply the connected edge bound to each native component graph and combine the component decompositions across the zero entries between components.

## References

- Truth anchor: `D5/S3/LinearAlgebra/SparsePositiveSpn.of_component_cycle_rank_le_two`
- Truth anchor: `D5/S3/LinearAlgebra/SparsePositiveSpn.of_connected_edge_bound`
- Truth anchor: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_partition`
- Truth anchor: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_positive_endpoints`
- Truth anchor: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_two_positive_pairs`
- Truth anchor: `D5/S3/LinearAlgebra/SparsePositiveSpn.spn_of_zero_row`
- Dependency: [D5/S3/LinearAlgebra/Copositive](Copositive.md)
- Dependency: [D5/S3/LinearAlgebra/CopositiveContact](CopositiveContact.md)
- Dependency: [D5/S3/LinearAlgebra/SpnReductions](SpnReductions.md)
