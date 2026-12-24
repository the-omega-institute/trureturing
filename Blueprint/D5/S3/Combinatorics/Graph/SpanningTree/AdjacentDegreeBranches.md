# Branches at a tight edge

## Abstract

A tight edge divides the rest of the partial tree into branches, each containing a leaf.

**Theorem 1.1 (Counting the branches).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.card_branchIndex_of_tight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.card_branchIndex_of_tight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Remove both endpoints of an edge whose tree-degree sum is k + 2. The components are indexed by the k incident edges other than the removed edge.

**Theorem 1.2 (Selecting branch leaves).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.exists_branch_leaves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.exists_branch_leaves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every component formed by removing the endpoints of a tree edge contains a leaf of the original tree. The selected leaves from distinct components are distinct.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.card_branchIndex_of_tight`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches.exists_branch_leaves`
- Dependency: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees](AdjacentDegreePartialTrees.md)
