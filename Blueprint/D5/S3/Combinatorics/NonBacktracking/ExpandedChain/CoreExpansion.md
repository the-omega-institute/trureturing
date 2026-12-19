# Recovering the simple subdivision

## Abstract

Every original vertex is either a branch or an interior position of exactly one unoriented strand.

**Definition 1.1 (Recover the original vertices).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.vertexEquiv`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.vertexEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A core edge of length L has L−1 internal positions. The equivalence maps branch and interior coordinates to the original graph vertices.

**Definition 1.2 (Recover the original edges).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.expandedEdgeEquiv`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.expandedEdgeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A slot is an edge and an index from zero to L−1. Its image is the original edge between consecutive positions.

**Theorem 1.3 (Exact slot endpoints).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.slot_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.slot_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The endpoints are consecutive interior positions, using branch labels at the two extremities.

**Theorem 1.4 (Edge surplus preserved).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.core_card_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.core_card_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The counts of introduced interior vertices and additional edges cancel, preserving edges minus vertices.

**Theorem 1.5 (Loop length).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.loop_length_ge_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.loop_length_ge_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Length one would be a self-edge and length two would be a reversing step.

**Theorem 1.6 (Unit parallel edges).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.unit_parallel_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.unit_parallel_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Two unit core edges with the same unordered pair of endpoints represent the same original edge, hence the same core edge.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.core_card_balance`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.expandedEdgeEquiv`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.loop_length_ge_three`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.slot_endpoints`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.unit_parallel_eq`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/ExpandedChain/CoreExpansion.vertexEquiv`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore](SuppressedCore.md)
