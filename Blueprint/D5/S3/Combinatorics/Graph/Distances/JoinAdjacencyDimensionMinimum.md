# Least order for failure of the additive four bound

## Abstract

The first counterexample to the additive four bound has twelve vertices.

**Definition 1.1 (The source graph H₄,₄).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44` (`✓ std3`).

*Citation.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Index the four rows and three columns from zero. Two vertices are adjacent exactly when their rows differ and either their columns differ or both columns are zero.

**Definition 1.2 (Counterexample orders).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.CounterexampleOrder`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.CounterexampleOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

An order n belongs to the set when some finite simple graph H of that order has a join with a 4-generator and adim₄(H) + 4 < adim₄(K₁ + H).

**Theorem 1.3 (Every 4-generator of the join is the entire vertex set).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_join_generator_eq_univ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_join_generator_eq_univ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For the new vertex and the column-zero vertex of any row, the four distinguishers are the new vertex and that entire row. The four tests together force all thirteen vertices.

**Theorem 1.4 (Join dimension thirteen).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_join_adim`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_join_adim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The entire 13-vertex join is a 4-generator by finite pair tests, and every 4-generator of the join contains all thirteen vertices.

**Theorem 1.5 (Original dimension eight).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_adim`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_adim` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

The eight vertices in columns one and two form a 4-generator by finite pair tests. The slope bound and the join dimension thirteen force every 4-generator of H₄,₄ to have at least eight vertices.

**Theorem 1.6 (The least counterexample order in Remark 7.4).**

$$\operatorname{IsLeast} ( \operatorname{CounterexampleOrders} , 12 )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four` (`✓ std3`). ∎

*Resolves.* `Problems/khan-hayat-haidar-2026-remark-7-4-least-counterexample-order` (proved) by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khan-hayat-haidar-2026-remark-7-4-least-counterexample-order","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Here CounterexampleOrders is the set of natural numbers n satisfying CounterexampleOrder(n). The verified source graph has order twelve and dimensions eight and thirteen, so it violates the additive four bound. The uniform bound through order eleven excludes every smaller feasible counterexample, including order eleven.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.CounterexampleOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_adim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_join_adim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.H44_join_generator_eq_univ`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.least_counterexample_order_four`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](JoinAdjacencyDimension.md)
