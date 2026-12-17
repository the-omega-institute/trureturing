# Kneser visibility maxima at orders k + 7 and k + 8

## Abstract

Exact mutual and outer fault-visibility maxima on the original two-element Kneser graph at orders k + 7 and k + 8 for every k ≥ 60.

These orders lie in Problem 1 of Cicerone's arXiv:2612.20000v1. Write N = (n choose 2) and B = (n − 3 choose 2). At both orders, 7 ≤ n ≤ 2k + 5 and k + 1 < B. With r = B − (k + 1), both orders satisfy n < 2r + 3.

The Kneser vertices are ground pairs, with adjacency given by disjointness. A distinct nonadjacent pair has union a ground triple. Its usable middle vertices are the omitted pairs disjoint from that triple. Definition 2.1 and Lemmas 4.1 and 6.5 give the mutual constraint on triples containing at least two selected pairs. Definition 2.2(ii) and Lemma 4.1 give the outer constraint on triples containing at least one selected pair. Each active triple requires at least k + 1 disjoint omissions.

For the upper bounds, thin a hypothetical larger selection to the first forbidden omission count. An active triple through each ground vertex then bounds the degree of that vertex in the omitted graph. Add isolated ground vertices to reach order k + 9. Complete the old part of any active padded triple to a triple in the original ground set without adding internal omissions. The original triple supplies k + 1 disjoint omissions for the padded triple. The exact maximum at order k + 9 requires at least k + 7 omissions, contradicting the first forbidden count.

**Theorem 1.1 (Exact mutual maximum at order k + 7).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-boundary-orders-mutual` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-boundary-orders-mutual","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For every k ≥ 60, the mutual maximum is N − k − 6. With k + 5 omissions, every vertex belongs to a triple containing at least two selected pairs. If exactly one selected pair contains a vertex, all omitted pairs contain that vertex, so the other endpoint of its selected pair can be joined to a third point by another selected pair.

Omit the k + 6 edges of a full star. A triple through the center contains at most one selected pair. Every other triple meets exactly three star edges and leaves at least k + 1 disjoint omissions.

**Theorem 1.2 (Exact mutual maximum at order k + 8).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-boundary-orders-mutual` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-boundary-orders-mutual","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For every k ≥ 60, the mutual maximum is N − k − 7. With k + 6 omissions, the same count of n − 2 omissions ensures an active triple through each vertex. The upper bound follows by padding to order k + 9.

Omit the k + 7 edges of a spanning path. Each triple meets at most six path edges, so the selection satisfies the outer rule and hence the mutual rule.

**Theorem 1.3 (Exact outer maximum at order k + 7).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-boundary-orders-outer` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-boundary-orders-outer","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For every k ≥ 60, the outer maximum is N − k − 7. With k + 6 omissions there is a selected pair avoiding each given vertex, since there are more than k + 6 ground pairs avoiding it. The pair and the vertex form an outer-active triple, so the upper bound follows by padding.

Omit the k + 7 edges of a spanning cycle. Its degree-two bound leaves at least k + 1 disjoint omissions for every triple.

**Theorem 1.4 (Exact outer maximum at order k + 8).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact` (`✓ std3`). ∎

*Resolves.* `Problems/cicerone-2026-kneser-boundary-orders-outer` (proved) by `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cicerone-2026-kneser-boundary-orders-outer","declaration_gid":"D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For every k ≥ 60, the outer maximum is N − k − 7. Every outer set is mutual, giving the upper bound. The omitted spanning path has k + 7 edges and leaves at least k + 1 disjoint omissions for every triple, giving attainment.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_eight_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.mutual_seven_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_eight_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBoundaryOrders.outer_seven_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibility](FaultVisibility.md)
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff](FaultVisibilityBelowCutoff.md)
