# Counting selected-leaf incidences

## Abstract

Off-path subtree surpluses and disjoint groups along the selected path bound the total incidences.

**Theorem 1.1 (Surplus off the selected path).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.off_path_subtree_incidence_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.off_path_subtree_incidence_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a rooted subtree off the selected path under the stated incidence restrictions, the number of vertices is at least the total number of selected-leaf incidences. The induction also supplies a unit surplus when the parent edge is tight, the root has degree two, and the parent has multiple incidences.

**Theorem 1.2 (Grouping the selected path).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.path_incidence_score`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.path_incidence_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum along the selected path is bounded by grouping each vertex with multiple incidences with its tight predecessor, successor, or an off-path subtree. The grouped contributions are disjoint.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.off_path_subtree_incidence_bounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.path_incidence_score`
- Dependency: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges](AdjacentDegreeIncidenceExchanges.md)
