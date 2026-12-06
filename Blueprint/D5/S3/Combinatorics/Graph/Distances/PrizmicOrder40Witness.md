# Exact cubic order-40 witness

## Abstract

An explicit connected simple cubic graph on forty vertices has diameter 5 and Wiener index 2474.

**Definition 1.1 (Witness edge list).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witnessEdges`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witnessEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The witness is represented by its 60 label-ordered edges on Fin 40.

**Definition 1.2 (Witness graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The witness graph has the explicit adjacency relation and is loopless and symmetric.

**Theorem 1.3 (Witness adjacency characterization).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_adj_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacency in the witness is equivalent to membership in either orientation of the explicit edge list.

**Theorem 1.4 (Witness class membership).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_in_class`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_in_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witness is connected and cubic.

**Theorem 1.5 (Witness diameter).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_diam`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_diam` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest shortest-path distance in the witness is 5.

**Theorem 1.6 (Witness Wiener index).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_wiener`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_wiener` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unordered shortest-path sum of the witness is exactly 2474.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witnessEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_adj_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_diam`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_in_class`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_wiener`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Bound](PrizmicOrder40Bound.md)
