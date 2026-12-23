# The high-fault outer visibility maximum

## Abstract

The high-fault outer maximum in the two-element Kneser graph is the larger of the star and join sizes, with two five-clique exceptions.

**Theorem 1.1 (Exact outer maximum on the original Kneser graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.outer_source_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.outer_source_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-high-fault-outer` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.outer_source_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-high-fault-outer","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.outer_source_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For natural numbers n and r with 7≤n and 2r+3≤n, take k=(n−3 choose 2)−1−r. Among finite sets satisfying the outer shortest-path condition on K(n,2), the greatest cardinality is 10 at (n,r)=(9,3) or (10,3), and max(n−1,2r+3) at every other point in the stated range.

A selected pair e activates every triple formed by adding one ground point to it. Counting degrees outside e bounds the number of selected disjoint pairs. At the two boundary orders, a residual matching or the single degree-two configuration would violate a further active-triple inequality in a sufficiently large family. Counting against two disjoint selected pairs then bounds the size, and equality at the boundary forces a complete graph on five ground points.

A full star attains n−1. The join of one edge with r+1 independent ground points attains 2r+3. A five-clique with the remaining ground points isolated attains 10 at the exceptional orders. The path-to-triple equivalence identifies these bounds with the maximum for Definition 2.2(ii) in the selected outer branch of Problem 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter.outer_source_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibility](FaultVisibility.md)
