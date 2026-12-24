# The threshold-two extremal count

## Abstract

An exact count of selected pairs under the threshold-two triple condition.

**Definition 1.1 (The cardinality function).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.mutualValue`

*Formalization.* `D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.mutualValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

In the range n≥7 and 2r+3≤n, the value is n−1+r if n≥2r+5 and n+r at n=2r+3 or 2r+4. The exceptions are 10 when r=1 and n is 7, 8, or 9, 11 when r=2 at those same orders, 15 when r=3 and n is 9, 10, 11, or 12, and 16 when (n,r)=(11,4).

**Theorem 1.2 (Maximum number of selected pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.mutual_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.mutual_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For natural numbers n and r with n≥7 and 2r+3≤n, select a family of pairs of ground points. Every triple containing at least two selected pairs must be disjoint from at most r selected pairs. Among these families, the greatest attainable cardinality is mutualValue(n,r).

A vertex of sufficiently high degree forces every active triple to contain it and bounds the residual matching. For lower maximum degree, counting incidences between pairs of neighbors and residual edges yields the upper bound. Stars with leaf matchings and cliques with an optional disjoint edge supply attainment. The original-graph mutual maximum uses this theorem with the mutual shortest-path bridge.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.mutualValue`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting.mutual_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibility](FaultVisibility.md)
