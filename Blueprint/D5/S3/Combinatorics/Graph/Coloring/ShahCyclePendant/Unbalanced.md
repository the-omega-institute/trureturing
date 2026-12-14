# Crossing and marked matrix reductions

## Abstract

A high-degree coloring reduces to a bipartite crossing and nine marked matrix cases.

**Theorem 1.1 (The high-degree reduction).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.copy_or_marked_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.copy_or_marked_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

Choose nine or ten red neighbors of the center, taking ten whenever available. Apply the bipartite alternative between eight of these neighbors and six vertices outside the chosen set and the center. A red path closes at the center and leaves five red neighbors unused. A blue cycle gives a partition into two sets of eight after the center is removed.

**Theorem 1.2 (The off-cycle side).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.off_cycle_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.off_cycle_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

Removing the center and eight cycle vertices from the seventeen-vertex host leaves eight vertices.

**Theorem 1.3 (Positive crossing constraints).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.red_neighbor_in_row`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.red_neighbor_in_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

Five blue cross edges from a marked row would give five leaves. An unmarked row can use the center as a blue leaf and needs only four blue cross edges.

**Theorem 1.4 (Negative crossing constraints).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.blue_edge_on_path`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.blue_edge_on_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

A seven-vertex red path with marked ends and five unused marks closes at the center and uses those marks for its pendant vertices.

**Theorem 1.5 (Forcing from the two cases).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.ordinaryForces_seventeen_of_cases`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.ordinaryForces_seventeen_of_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

The balanced result covers degree eight throughout. Otherwise one color has a vertex of degree at least nine. The bipartite alternative and forcing in every marked cycle give the upper bound.

**Theorem 1.6 (Simultaneous lexicographic order).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.lex_relabel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.lex_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

A lexicographically maximal rectangular Boolean matrix among the permutations of rows and columns within their respective marked and unmarked blocks has both axes in decreasing lexicographic order.

**Theorem 1.7 (The avoiding matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.exists_avoidingMatrix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.exists_avoidingMatrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

Put the marks first within each side. A lexicographically maximal matrix over the remaining row and column permutations satisfies both order constraints. The row and path constraints follow from the two color avoidance hypotheses.

**Theorem 1.8 (Exact order from finite obligations).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.ramsey_seventeen_of_certificates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.ramsey_seventeen_of_certificates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Om Shah (2026). *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k≥4*. DOI: [10.48550/arXiv.2612.03131](https://doi.org/10.48550/arXiv.2612.03131). URL: <https://arxiv.org/html/2612.03131v1#S6.Thmtheorem1>.

*Commentary.*

The bipartite alternative and exclusion of the nine marked matrices give forcing at order seventeen. The two-clique coloring gives avoidance at every smaller order. The companion bipartite and exact results discharge the finite hypotheses by kernel-checked replay.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.blue_edge_on_path`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.copy_or_marked_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.exists_avoidingMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.lex_relabel`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.off_cycle_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.ordinaryForces_seventeen_of_cases`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.ramsey_seventeen_of_certificates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.red_neighbor_in_row`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant](../ShahCyclePendant.md)
