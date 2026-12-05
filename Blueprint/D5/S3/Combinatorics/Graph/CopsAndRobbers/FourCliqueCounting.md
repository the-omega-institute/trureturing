# Counting distinct labeled four-clique graphs

## Abstract

The exceptional fraction of distinct labeled graphs admitting a partition into at most four cliques tends to zero.

**Definition 1.1 (The counted class).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourClique`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourClique` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

The vertices are the fixed labels Fin n. A graph belongs to the class if some assignment of the labels to four parts makes each part a clique. Empty parts are allowed. Each edge set contributes once, even if it admits several such assignments.

**Definition 1.2 (The two bad events).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourCopException`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourCopException` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

The graph is disconnected, or a team of fewer than four cops can force capture in the finite-horizon game.

**Theorem 1.3 (The exceptional fraction tends to zero).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.typical_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.typical_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

For every order n, divide the number of graphs in the counted class satisfying either bad event by the number of graphs in that class. The real ratio tends to zero as n tends to infinity through the naturals.

For a prescribed partition, cross edges are Boolean choices. A candidate robber destination uses at most four bits, and distinct destinations give disjoint blocks of bits. A union bound over probes now bounds the bad pairs with balanced parts. A balanced reference assignment and the cross-edge count bound the contribution of unbalanced assignments.

An anchor certificate requires every vertex outside the chosen anchors to have a nonneighbor among the twenty anchors in every other part. The certificate holds for a fraction at least (1023/1024) to the power n on each balanced assignment. A certified graph and its eighty ordered anchors recover the assignment, so there are at most n to the power eighty certificates per graph under the chosen anchor rule. This gives the distinct-graph denominator needed to retain exponential decay.

Each independent set has at most one vertex per part, so a graph in the class won by fewer cops than its independence number lies in the exceptional set. Applying the limit to all labeled graphs avoiding an induced nine-cycle additionally requires the Balogh–Butterfield estimate for the fraction outside the four-clique class.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourClique`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourCopException`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.typical_four`
- Dependency: [D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension](CopExtension.md)
