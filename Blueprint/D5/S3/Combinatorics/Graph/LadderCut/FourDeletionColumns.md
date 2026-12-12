# Four-deletion faces in column coordinates

## Abstract

Projection to occupied columns detects connectivity in a circular or Möbius ladder. For n ≥ 5 this gives the facets of the four-deletion cut complex.

**Definition 1.1 (Components of the occupied-column graph).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.rowComponentEquivColumn`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.rowComponentEquivColumn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Project each surviving vertex to its column. The surviving rung joins both vertices when both remain, and every projected rail edge has a surviving lift. This gives an equivalence of connected components.

**Theorem 1.2 (Connectivity after projection).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.row_connected_iff_column_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.row_connected_iff_column_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projection preserves and reflects connectivity, including the requirement that the graph has a vertex.

**Definition 1.3 (The three disconnecting patterns).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionPattern`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two empty columns disconnect the ladder exactly when they are nonadjacent. With one empty column, a blocked boundary with two occupied ends disconnects the surviving path. With no empty column, two distinct blocked boundaries disconnect the cycle. At an occupied blocked boundary, the two unique survivors are unmatched by the rail edges.

**Theorem 1.4 (Disconnection after four deletions).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.row_not_connected_iff_fourDeletionPattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.row_not_connected_iff_fourDeletionPattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each empty column spends two deletions, and a column with a single deletion spends one. For a four-element deletion set the three patterns exhaust the possibilities for disconnection.

**Definition 1.5 (The cut complex).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionCutComplex`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionCutComplex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The faces are nonempty subsets of four-element deletion sets whose complements induce disconnected graphs.

**Theorem 1.6 (Facets of the cut complex).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionCutComplex_facet_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionCutComplex_facet_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A facet is exactly a four-element deletion set with one of the three disconnecting column patterns.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionCutComplex`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionCutComplex_facet_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.fourDeletionPattern`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.rowComponentEquivColumn`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.row_connected_iff_column_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.row_not_connected_iff_fourDeletionPattern`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows](BipartiteLadderRows.md)
