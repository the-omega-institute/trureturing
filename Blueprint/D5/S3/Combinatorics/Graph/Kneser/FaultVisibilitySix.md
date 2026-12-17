# Kneser visibility maxima at order k + 6

## Abstract

For each natural k ≥ 60 at order n = k + 6, the original Kneser graph has exact mutual and outer fault-visibility maxima (n choose 2) − k − 5 and (n choose 2) − k − 8, respectively.

The order n = k + 6 lies in the range of Problem 1 of Cicerone's arXiv:2612.20000v1. For k ≥ 60, it satisfies 7 ≤ n ≤ 2k + 5 and k + 1 < (n − 3 choose 2). The selected vertices are two-element subsets of an n-element ground set, with adjacency given by disjointness.

**Theorem 1.1 (Exact mutual maximum).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-plus-six-mutual` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-plus-six-mutual","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For k ≥ 60 and n = k + 6, the greatest attainable mutual cardinality is (n choose 2) − k − 5. Each distinct nonadjacent pair of selected vertices requires k + 1 internally disjoint original shortest paths whose internal vertices are outside the selection.

A triple containing at least two selected pairs requires k + 1 omitted pairs disjoint from the triple. Thin any larger family to one with k + 4 omissions. Each ground vertex lies in an active triple, so each omitted degree is at most three. The degree sum forces enough vertices of degree at least two to choose three pairwise nonadjacent ones. Their triple is active and meets more than three omitted edges, contradicting the required number of disjoint omissions.

Omit all k + 5 edges of a full star. A triple containing the center has only one selected pair, so every active triple consists of three leaves. It meets exactly three omitted edges, one per leaf, leaving exactly k + 2 omitted edges disjoint from it. This meets the threshold of k + 1.

**Theorem 1.2 (Exact outer maximum).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-plus-six-outer` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-plus-six-outer","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For k ≥ 60 and n = k + 6, the greatest attainable outer cardinality is (n choose 2) − k − 8. Each distinct nonadjacent pair with at least one selected endpoint requires k + 1 internally disjoint original shortest paths whose internal vertices are outside the selection.

A triple containing at least one selected pair requires k + 1 omitted pairs disjoint from the triple. Thin any larger family to one with k + 7 omissions. Every ground vertex lies in an active triple, so its omitted degree is at most six. The degree sum gives at least fourteen vertices of degree at least two and a vertex of maximum degree at least three. An active triple through that vertex and two of the high-degree vertices outside its closed neighborhood meets at least seven omissions. When the maximum degree is three, choose the two other vertices nonadjacent as well.

Omit a disjoint four-vertex clique and a cycle on the remaining vertices. An active triple has at most two clique vertices. With two, the clique vertices share an omitted edge, which limits the total number of touched omissions to seven. There are k + 8 omissions, so each active triple leaves at least k + 1 disjoint from it.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.mutual_six_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix.outer_six_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders](FaultVisibilityBoundaryOrders.md)
