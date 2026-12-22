# Universal cubic order-42 Wiener lower bound

## Abstract

Every simple cubic graph on forty-two vertices with diameter at least seven has Wiener index at least 2787.

**Definition 1.1 (Vertex type).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The graph is considered on the forty-two-element type Fin 42.

**Definition 1.2 (Order-42 cubic graph class).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.InClass`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.InClass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

InClass G means that G is connected and every vertex has degree 3.

**Definition 1.3 (Wiener index).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.wiener`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.wiener` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Wiener index is the sum of Mathlib shortest-path distances over strictly increasing pairs of vertices, so every unordered distinct pair is counted once.

**Theorem 1.4 (Diameter-seven lower bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.wiener_ge_2787_of_diam_ge_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.wiener_ge_2787_of_diam_ge_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every graph on Fin 42 that is cubic and has diameter at least 7, the Wiener index is at least 2787. The diameter threshold implies connectedness by Mathlib’s connected_iff_diam_ne_zero. The ordered baseline is 5502. Two disjoint radius-two balls around vertices at distance at least 7 force the sum of ball deficits and distance excess to be at least 72, giving 2W ≥ 5574.

**Theorem 1.5 (Moore diameter lower bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.four_le_diam`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.four_le_diam` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every graph in InClass has diameter at least 4 because a cubic radius-three ball has at most 22 vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.InClass`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.four_le_diam`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.wiener`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.wiener_ge_2787_of_diam_ge_seven`
