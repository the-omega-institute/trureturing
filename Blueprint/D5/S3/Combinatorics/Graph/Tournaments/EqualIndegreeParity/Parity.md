# The parity tournament and its regular induced selections

## Abstract

Sorted odd selections with alternating label parity induce regular tournaments.

**Definition 1.1 (Parity tournament orientation).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.tournament`

*Formalization.* `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.tournament` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An increasing pair is oriented forward exactly when the labels have the same parity. A decreasing pair is oriented forward in the listed order exactly when the label parities differ.

**Theorem 1.2 (Regularity of a sorted alternating selection).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.regular_of_sorted_alternating`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.regular_of_sorted_alternating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the selected set has 2k + 1 vertices and consecutive labels in increasing order have opposite parities. The vertex at index i has floor(i/2) earlier and k − floor(i/2) later incoming neighbors. Every selected vertex therefore has induced indegree k.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.regular_of_sorted_alternating`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/Parity.tournament`
