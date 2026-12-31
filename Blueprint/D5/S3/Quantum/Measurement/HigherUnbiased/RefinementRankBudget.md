# Directed rank-one budget and nonsingular-incidence saturation

## Abstract

Global finite-incidence endgame for arbitrary continuous complex refinement of binary elliptic-spread quaternionic Pauli MUBs.

The written quantum proof derives actual common Bloch row-space orthogonality, the rank-one neighbor character constraint and the exact three-member nonsingular perpendicular count from the Pauli geometry, for every binary elliptic spread at quaternionic dimension at least four. The native module formalizes the complete global finite combinatorial endgame on the directed rank-one relation, the literal missing-axis label sets and aligned-contact injections: all nonaligned members are eliminated, including exceptional dimension four. The operator and character-to-incidence bridges remain written and exactly replayed, not asserted kernel-verified here.

**Theorem 1.1 (Directed rank-one edge membership).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.mem_edges`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.mem_edges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each edge is exactly one distinct source and target in the chosen finite member set.

**Theorem 1.2 (Directed edge-cardinality decomposition).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.edges_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.edges_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count the genuinely disjoint outgoing fibers.

**Theorem 1.3 (Complete ordered off-diagonal carrier).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.all_edges_card`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.all_edges_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each source has card(S) minus one possible targets.

**Theorem 1.4 (Rank-one cover of all unordered pairs).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.edge_cover_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.edge_cover_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The directed edges and their reversals cover the complete ordered off-diagonal carrier.

**Theorem 1.5 (At most five non-Pauli-aligned members).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.nonPauli_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.nonPauli_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At least one rank-one side on every pair and at most two outgoing neighbors force this bound.

**Theorem 1.6 (Exact saturation on five members).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.rank_five_saturation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.rank_five_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At equality every member has exactly two outgoing rank-one neighbors.

**Theorem 1.7 (Only the exceptional four-dimensional case can survive).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.dimension_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.dimension_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The aligned-contact injection and size budget force d=4, five nonaligned members, four aligned members.

**Theorem 1.8 (Global finite-incidence exclusion including d=4).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.no_nonPauli`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.no_nonPauli` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The contact injection saturates the missing-axis label set, and two rank-one neighbors then supply four distinct members incident to one nonsingular label, contrary to the triple bound.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.all_edges_card`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.dimension_budget`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.edge_cover_lower`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.edges_card`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.mem_edges`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.no_nonPauli`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.nonPauli_budget`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.rank_five_saturation`
