# Walk probabilities and profile frequencies

## Abstract

Uniform-neighbor survival is a linear readout of local profile frequencies.

**Theorem 1.1 (Survival as a ratio of walk counts).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward.probability_eq_walk_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward.probability_eq_walk_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a finite simple d-regular graph, for each starting color and length t, the ratio sums over all vertices of the starting color. The numerator counts length-t walks of the original graph whose visited vertices all have the starting color. The denominator counts all length-t walks from those starts, with arbitrary endpoints and revisits. For positive degree and a nonempty starting class every such unrestricted walk has the same probability.

**Theorem 1.2 (From graphs to rational profiles).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward.exists_feasible_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward.exists_feasible_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonempty finite simple regular graph of degree d > 0 with equal-sized color classes induces feasible rational frequencies at every natural length t. A profile records the vertex color, the monochromatic walk counts at all lengths from zero to t, and the number of neighbors of each walk-count type. Frequencies are nonnegative, each color has mass one half, and symmetry of edges balances the two directed stub masses between each pair of types. The linear readout of these frequencies is the uniform-neighbor survival pair.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward.exists_feasible_probability`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward.probability_eq_walk_ratio`
