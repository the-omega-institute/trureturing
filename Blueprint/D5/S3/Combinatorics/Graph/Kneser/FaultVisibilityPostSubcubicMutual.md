# Exact mutual Kneser visibility above the subcubic interval

## Abstract

For natural n and k with n ≥ 100 and ⌊3n/2⌋ < k + 10 ≤ 2n − 4, the greatest cardinality of a MutualShortest selection in K(n, 2) is (n choose 2) − m. Take m = k + 7 if k + 7 ≤ ⌊(3n − 3)/2⌋. Otherwise take m = k + 8 if k + 8 ≤ ⌊3n/2⌋, then m = k + 9 if k + 9 ≤ ⌊(3n + 3)/2⌋, and m = k + 10 if all three tests fail. The value is attained.

**Theorem 1.1 (Four-branch mutual maximum).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-post-subcubic-mutual` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-post-subcubic-mutual","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For natural n and k with n ≥ 100 and ⌊3n/2⌋ < k + 10 ≤ 2n − 4, the greatest cardinality of a MutualShortest selection in K(n, 2) is (n choose 2) − m. Take m = k + 7 if k + 7 ≤ ⌊(3n − 3)/2⌋. Otherwise take m = k + 8 if k + 8 ≤ ⌊3n/2⌋, then m = k + 9 if k + 9 ≤ ⌊(3n + 3)/2⌋, and m = k + 10 if all three tests fail. The value is attained.

This interval lies within Problem 1 of Cicerone (arXiv:2612.20000v1). MutualShortest requires k + 1 internally disjoint original shortest paths, with internal vertices outside the selection, for each distinct nonadjacent pair of selected vertices. Such a pair has a ground triple as its union. An active ground triple spans at most one omitted pair and must leave at least k + 1 omitted pairs disjoint from it.

The upper bound tests one fewer omission than the proposed value. A feasible omission graph at any tested count has a universal vertex. Without one, every vertex lies in an active triple and has degree at most eight. The degree sum forces at least sixteen vertices of degree at least three. Two of them outside the closed neighborhood of a vertex of degree at least four would touch at least nine edges together with it. With maximum degree three, an independent triple of degree-three vertices also touches nine edges.

Delete the universal center. On the leaves, every pair extends to an active triple with a positive-degree leaf nonadjacent to both. At k + 6 omissions the residual touch cap is two, which forces degree zero and contradicts the positive residual edge count. For caps three, four, and five, the degree sums are at most n − 1, n − 1 + 3, and n − 1 + 6, respectively. Adding the full star gives the three tested capacities.

For attainment, keep the full star and build zero, one, or two disjoint triangles with a matching on the other leaves, or a cycle for the last branch. A triangle touched by t selected leaves contributes at most t + 1 edges for positive t. Every leaf triple therefore satisfies its branch cap, which survives deleting residual edges to reach m. Each triple through the center spans at least two omitted star edges. The complement of the omitted pairs attains the stated cardinality.

**Theorem 1.2 (Mutual maximum with two-center omissions).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_two_center_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_two_center_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-two-center-mutual` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_two_center_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-two-center-mutual","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_two_center_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For natural n and k with n ≥ 100 and 2n − 13 ≤ k ≤ 2n − 10, the greatest cardinality of a MutualShortest selection in K(n, 2) is (n choose 2) − m. The attained omission counts at k = 2n − 13, 2n − 12, 2n − 11, and 2n − 10 are respectively m = 2n − 4, 2n − 4, 2n − 4, and 2n − 3.

In this range of Cicerone's Problem 1, the vertices of K(n, 2) are ground pairs and adjacency is disjointness. MutualShortest requires k + 1 internally disjoint shortest paths in the original graph for each distinct nonadjacent pair of selected vertices, with all internal vertices outside the selection.

Omit every pair joining two fixed centers to the other n − 2 points. At k = 2n − 10 also omit the pair of centers. A triple meeting a center spans at least two omitted edges. Each triple on the other points meets exactly six omitted edges and leaves at least k + 1 disjoint omitted pairs. Taking the complement gives attainment.

For the first three values of k, retaining a subfamily of the shortest paths gives the mutual condition at k = 2n − 14. The preceding interval already requires at least 2n − 4 omissions there.

At the fourth value, a larger selection could be thinned to 2n − 4 omissions. Every triple spanning at most one omitted edge would then have to meet at most five omitted edges. A universal vertex leaves a graph with n − 3 edges and a residual cap of two, contradicting the residual bound. If every vertex lies in such a triple, all degrees are at most five and the degree sum yields three independent vertices of degree at least two. In the remaining case a vertex outside every such triple and a nonneighbor are adjacent to all other vertices. Their edges exhaust the graph, and three of the other vertices meet six edges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_post_subcubic_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual.mutual_two_center_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples](FaultVisibilityActiveTriples.md)
