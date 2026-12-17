# Active triples after deleting a universal vertex

## Abstract

Deleting a universal vertex preserves the internal edge count of each surviving triple and removes exactly three edges that touch it.

**Theorem 1.1 (Transport of the active-triple cap).**

Lean statement: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples.cap_induce_without_universal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples.cap_induce_without_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serafino Cicerone (2026). *Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two*. DOI: [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000). URL: <https://arxiv.org/abs/2612.20000v1>.

*Commentary.*

Suppose every triple spanning at most one edge touches at most c + 3 edges. After deleting a universal vertex, every triple spanning at most one edge touches at most c edges.

Deleting a universal vertex preserves the internal edge count of each surviving triple and removes exactly three edges that touch it.

Adjacency within a surviving triple is inherited. Each of its three vertices loses one neighbor, and the sum of the three degrees counts each internal edge twice. Subtracting the internal edge count gives the touching count and hence the residual cap.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityActiveTriples.cap_induce_without_universal`
- Dependency: [D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval](FaultVisibilityInterval.md)
