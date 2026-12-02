# Component counts for a finite family of edges

## Abstract

A deficit in the number of listed edges forces unmarked vertices in two components.

**Definition 1.1 (Endpoint graph).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.endpointGraph`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.endpointGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite family lists pairs of vertices. Its underlying simple graph joins distinct vertices that occur together in either order. Each listed pair, including loops and repeated pairs, counts once in its component.

**Theorem 1.2 (Two components with unmarked vertices).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.exists_unmarked_of_card_add_two_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.exists_unmarked_of_card_add_two_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a distinguished vertex and two ways to mark one endpoint of each listed edge. If the family size plus two is less than the number of vertices, two distinct components away from the distinguished vertex each have one more vertex than listed edge. In the first component some vertex misses the first marking. In the second some vertex misses the second marking.

## References

- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.endpointGraph`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.exists_unmarked_of_card_add_two_lt`
