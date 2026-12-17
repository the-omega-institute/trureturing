# Fault-tolerant visibility in the two-element Kneser graph

## Abstract

Shortest paths in the two-element Kneser graph correspond to pairs outside active triples.

**Definition 1.1 (Internally disjoint shortest paths).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.ShortestClear`

*Formalization.* `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.ShortestClear` (`✓ std3`).

*Citation.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

For two distinct nonadjacent Kneser vertices a and b, k-clear means that k+1 shortest paths in the original graph join a to b. Their internal vertices are outside the selected family and no internal vertex lies on two paths.

**Definition 1.2 (The active-triple condition).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.TripleFeasible`

*Formalization.* `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.TripleFeasible` (`✓ std3`).

*Citation.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

If a triple contains at least the specified number of selected pairs, at most r selected pairs are wholly outside the triple.

**Theorem 1.3 (Outer visibility uses triples containing one selected pair).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.outer_shortest_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.outer_shortest_bridge` (`✓ std3`). ∎

*Citation.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

If k+1+r equals the binomial coefficient (n−3 choose 2), the outer shortest-path condition is equivalent to triple feasibility with threshold 1. The equality forces n to be at least 5 because the coefficient is positive. The union of two distinct nonadjacent endpoint pairs is a triple. The equality makes the bound of r selected pairs in the complement equivalent to having at least k+1 available middle vertices there. Each triple containing a selected pair is the union of such endpoints.

**Theorem 1.4 (Mutual visibility uses triples containing two selected pairs).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.mutual_shortest_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.mutual_shortest_bridge` (`✓ std3`). ∎

*Citation.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

If k+1+r equals the binomial coefficient (n−3 choose 2), the mutual shortest-path condition is equivalent to triple feasibility with threshold 2. The positive coefficient forces n to be at least 5. Two distinct selected pairs in a triple supply the endpoints. Each pair in the complement outside the selected family supplies a length-two geodesic, and the equality translates the required path count into the bound of r selected pairs in the complement.

**Theorem 1.5 (The high-fault parameters lie in Problem 1).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.high_fault_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.high_fault_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

If n is at least 7 and 2r+3 is at most n, set B to (n−3 choose 2) and k to B−1−r. Then k+1+r=B, 1≤k, n≤2k+5 and k<B.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.ShortestClear`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.TripleFeasible`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.high_fault_parameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.mutual_shortest_bridge`
- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibility.outer_shortest_bridge`
