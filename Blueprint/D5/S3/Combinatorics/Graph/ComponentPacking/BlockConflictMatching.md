# Matching Incidences in Block Conflict Graphs

## Abstract

A matching bounds the sum of vertex-cover sizes over an indexed family of induced subgraphs. A violating involution with even true support and no fixed true point gives two disjoint conflict edges.

**Definition 1.1 (Disjoint edges).**

Lean statement: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.EdgePacking`

*Formalization.* `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.EdgePacking` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every index chooses an adjacent ordered pair. The two endpoint maps are injective and their images are disjoint.

**Definition 1.2 (Co-occurrences).**

Lean statement: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.incidence`

*Formalization.* `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.incidence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the block indices containing both endpoints. Two indices can represent the same block.

**Definition 1.3 (Packed edges in a block).**

Lean statement: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.present`

*Formalization.* `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.present` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Retain the indices for which both endpoints belong to the block.

**Theorem 1.4 (Sharp incidence bound for a matching).**

Lean statement: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.incidence_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.incidence_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In each block, a vertex cover contains at least one endpoint of every retained edge. Choosing such an endpoint gives an injection into the cover. Summing over blocks and interchanging the two finite counts gives the incidence lower bound. The finite omitted sets may include vertices outside the blocks, while their restrictions must cover the induced graphs.

If every edge visible in some block belongs to the packing, one selected endpoint per retained edge covers the induced graph. Endpoint injectivity gives equality. If every distinct pair appears in the same number of blocks, the lower bound is that number times the size of the packing.

**Definition 1.5 (Disagreeing pairs across columns).**

Lean statement: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.involutionGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.involutionGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An edge records two rows that a column pairs by its involution and labels differently in that same column. Several columns can give the same edge.

**Theorem 1.6 (Parity of mixed pairs in a violating column).**

Lean statement: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.exists_two_conflicts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.exists_two_conflicts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a violating column, the rows labeled true split into pairs where both endpoints are true and single true endpoints of mixed pairs. The first part is even because the involution has no fixed true point, and the total true support is even. Subtracting the first part leaves even cardinality in the mixed part.

One column with all these properties suffices. Its violation makes the second part nonempty. Two distinct true endpoints from that part have different false partners and give two disjoint edges in that same column. If each pair occurs in λ blocks, the two edges give a lower bound of 2λ on the sum of the cover sizes. Exactly two disjoint conflict edges suffice for equality, even when multiple columns give those same edges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.EdgePacking`
- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.exists_two_conflicts`
- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.incidence_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.involutionGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/ComponentPacking/BlockConflictMatching.present`
