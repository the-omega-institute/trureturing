# Exchanges across branch cuts

## Abstract

Tree exchanges limit incidences from selected leaves to vertices in other branches.

**Theorem 1.1 (The predecessor of an external incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.branch_predecessor_degree_eq_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.branch_predecessor_degree_eq_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along the path to a selected branch leaf, an incidence from a leaf of a different branch at a vertex beyond the root forces that vertex's predecessor to have tree degree two, under the extremal-tree and cross-branch hypotheses.

**Theorem 1.2 (Exchanges across nested cuts).**

Lean statement: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.no_two_leaf_incidences_across_nested_cuts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.no_two_leaf_incidences_across_nested_cuts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two incompatible selected-leaf incidences across nested tree cuts are excluded by cutting the two tree edges and reconnecting with the ambient incidences. The exchange is assessed with the edge degree bound and the extremal leaf count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.branch_predecessor_degree_eq_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.no_two_leaf_incidences_across_nested_cuts`
- Dependency: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeBranches](AdjacentDegreeBranches.md)
