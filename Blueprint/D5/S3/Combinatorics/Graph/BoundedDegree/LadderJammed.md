# Jammed configurations of open ladders

## Abstract

Local column transitions count maximal independent sets of a two-row strip at every occupancy.

Higuita-Diaz, López and Roldán-Correa identify two-row ladders as an open family for the sequential-versus-static occupancy comparison. A jammed configuration is a maximal independent vertex set. [arXiv:2611.14718v3, §5.5](https://arxiv.org/html/2611.14718v3#S5.SS5.p2)

**Definition 1.1 (Full columns and singleton ends).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.columns`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.columns` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Take m copies of the two-row column. Prepend the left singleton column when supplied and append the right singleton column when supplied.

**Definition 1.2 (Graph of a column profile).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Use the induced subgraph of the box product of the column path with the complete graph on two rows. A vertex survives exactly when its row is available in its column.

**Definition 1.3 (Open ladder with ends).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.graphWithEnds`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.graphWithEnds` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

The column profile has m full columns between the optional singleton ends. At m = 0 it gives the empty graph, one vertex, or two vertices joined exactly when both ends have the same row.

**Definition 1.4 (Local column transition).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.Step`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.Step` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

An occupied column uses an available row and neither adjacent choice uses that row. For an empty column, each available row must be occupied in at least one adjacent column.

**Definition 1.5 (Boundary conditions for the transfer).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.ValidFrom`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.ValidFrom` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Each column obeys the local transition. The left neighbor of the first column is prescribed and the right neighbor of the final column is empty.

**Definition 1.6 (Transfer words and jammed configurations).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedEquiv`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

With both exterior choices empty, the finite words of valid column choices are in bijection with the jammed sets. The map selects the indicated vertex of every occupied column. Its inverse reads occupancy by column. Rungs prevent two simultaneous choices in a column, and horizontal edges supply domination of empty columns.

**Definition 1.7 (Rank of a column word).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.rank`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.rank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Rank counts the columns with a selected row.

**Theorem 1.8 (The bijection preserves occupancy).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedEquiv_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedEquiv_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

For every column profile and every valid word, the associated jammed set has cardinality equal to the rank of the word. Projection to columns is a bijection onto its occupied columns.

**Definition 1.9 (Transfer recurrence by rank).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.transfer`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.transfer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Fix the left neighbor and the first choice. For each possible next choice, check the transition at the first column and recurse on the suffix with the remaining rank. An empty suffix contributes one exactly when its first choice is empty and the remaining rank is zero.

**Definition 1.10 (Jammed configurations at a fixed rank).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedRankCount`

*Formalization.* `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedRankCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

Count the jammed sets with exactly the prescribed number of vertices.

**Theorem 1.11 (Exact rank count).**

Lean statement: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedRankCount_eq_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedRankCount_eq_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robinson Higuita-Diaz, Lykos López, Alejandro Roldán-Correa (2026). *Random Sequential Adsorption versus the Uniform Ensemble of Jammed Configurations: Stochastic Dominance on Graphs*. URL: <https://arxiv.org/html/2611.14718v3#S5.SS5.p2>.

*Commentary.*

For every finite column profile and every natural rank, the number of jammed sets at that rank is the sum of the three transfer counts with empty left exterior, over the empty choice and either occupied row. The recurrence checks original row labels at both ends.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.Step`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.ValidFrom`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.columns`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.graphWithEnds`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedEquiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedEquiv_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedRankCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.jammedRankCount_eq_transfer`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.rank`
- Truth anchor: `D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.transfer`
- Dependency: [D5/S3/Combinatorics/Graph/BoundedDegree/ParkingConjecture52](ParkingConjecture52.md)
