# Attaining graphs

## Abstract

The largeGraph and smallGraph definitions use the admissible optimal tuples to construct actual simple subdivisions.

**Definition 1.1 (Large-order winner).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.largeGraph`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.largeGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The canonical balanced hub subdivision exists for total edge length at least twelve.

**Definition 1.2 (Small-order winners).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.smallGraph`

*Formalization.* `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.smallGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The six listed tuples define actual simple graphs.

**Theorem 1.3 (Large-order attainment).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.large_graph_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.large_graph_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For every m≥12, the constructed graph is connected, has minimum degree at least two, m−2 vertices and m edges, and attains the sharp hub value.

**Theorem 1.4 (Small-order attainment).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.small_graph_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.small_graph_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For every index zero through five, the constructed graph has the required connectedness, minimum degree, vertex count, edge count and sharp metric.

**Theorem 1.5 (Exact small-order metric).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.small_graph_values`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.small_graph_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The respective actual graph values are 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.largeGraph`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.large_graph_spec`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.smallGraph`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.small_graph_spec`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.small_graph_values`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub](Hub.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Realization](Realization.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/SmallOrders](SmallOrders.md)
