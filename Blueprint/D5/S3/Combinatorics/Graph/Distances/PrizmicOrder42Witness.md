# Exact cubic order-42 witness

## Abstract

An explicit connected simple cubic graph on forty-two vertices has diameter 5 and Wiener index 2783.

**Definition 1.1 (Witness graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The witness uses the supplied graph6 adjacency lists on Fin 42. Each list contains three distinct neighbors, excludes its vertex, and satisfies adjacency symmetry.

**Theorem 1.2 (Witness class membership).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_in_class`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_in_class` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The witness is connected and cubic.

**Theorem 1.3 (Witness diameter).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_diam`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_diam` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The largest shortest-path distance in the witness is 5.

**Theorem 1.4 (Witness Wiener index).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_wiener`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_wiener` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The distance certificate checks the zero labels, the one-step edge bound, and the existence of a step decreasing each positive label. The resulting shortest-path distances sum to 2783 over unordered pairs.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_diam`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_in_class`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_wiener`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound](PrizmicOrder42Bound.md)
