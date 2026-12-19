# Recovering the simple subdivision

## Abstract

Internal positions have fresh labels indexed by their core edge. Every original vertex is a branch or belongs to exactly one indexed interior.

**Definition 1.1 (Branches and interiors recover the graph vertices).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.vertexEquiv`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.vertexEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A core edge of length L has L minus one internal vertices. The vertex equivalence includes each branch and maps each interior label to the corresponding degree-two vertex.

**Definition 1.2 (Subdivision slots recover the graph edges).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.expandedEdgeEquiv`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.expandedEdgeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A slot consists of a core edge of length L and an index from zero through L minus one. Its two endpoints are consecutive positions, with the branch labels at the extremities.

**Theorem 1.3 (Exact endpoints in vertex coordinates).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.slot_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.slot_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first endpoint is the initial branch at slot zero and otherwise the previous interior position. The second endpoint is the terminal branch at the final slot and otherwise the next interior position.

**Theorem 1.4 (The number of edges minus vertices is preserved).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.core_card_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.core_card_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vertex and edge counts cancel one internal vertex per extra edge introduced on each strand. Thus the original graph and the core have the same edge surplus.

**Theorem 1.5 (A loop has length at least three).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.loop_length_ge_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.loop_length_ge_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Length one would give a self-edge and length two would give a reversing step.

**Theorem 1.6 (A parallel class has at most one unit edge).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.unit_parallel_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.unit_parallel_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two length-one core edges with the same unordered pair of endpoints would give the same original edge and hence the same reversal pair.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.core_card_balance`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.expandedEdgeEquiv`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.loop_length_ge_three`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.slot_endpoints`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.unit_parallel_eq`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.vertexEquiv`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore](SuppressedCore.md)
