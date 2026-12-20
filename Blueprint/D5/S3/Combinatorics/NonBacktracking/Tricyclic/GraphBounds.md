# Actual graph upper bounds

## Abstract

The labeled suppression data transports the row optimization to all finite connected simple graphs with minimum degree at least two and edge count n+2.

**Theorem 1.1 (Minimum possible order).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.order_ge_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.order_ge_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The simple graph edge-count bound forces n≥4 when m=n+2.

**Theorem 1.2 (Large-order graph bound).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_large_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_large_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For n≥10 the sharp bound holds, with equality exactly when the actual normalized core is the hub with unit bridges and balanced cycle lengths.

**Theorem 1.3 (Small-order graph bound).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_small_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_small_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

For orders 4 through 9 equality holds exactly for an actual normalized labeling with the row and length tuple from the certified table.

**Theorem 1.4 (All admissible orders).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The two order ranges combine into one sharp upper bound and equivalent condition on the actual normalized suppressed core.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_large_optimum`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_optimum`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.dartKemeny_small_optimum`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphBounds.order_ge_four`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/GraphCore](GraphCore.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Hub](Hub.md)
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/SmallOrders](SmallOrders.md)
