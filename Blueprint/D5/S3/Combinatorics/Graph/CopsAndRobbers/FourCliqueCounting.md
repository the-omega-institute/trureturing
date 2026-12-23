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

For a prescribed assignment, cross edges are Boolean choices. Fix a probe consisting of that assignment, a robber vertex, a placement of fewer than four cops, and a target part unoccupied by the cops. A candidate destination is a vertex of the target part distinct from the robber vertex. It tests at most four cross-edge bits, one for each distinct cop or robber vertex outside that part. Within this probe, distinct destinations give disjoint blocks of bits. The same edge can be tested in several probes. A union bound over probes bounds extension failure on balanced assignments. A balanced reference assignment and the cross-edge count bound the contribution of unbalanced assignments.

An assignment is balanced when every part has at least the integer quotient of n by eight vertices. For n at least 1024, choose twenty distinct anchors in each part of every balanced assignment. The certificate requires every nonanchor vertex to have a nonneighbor among the twenty anchors in each other part. For each such assignment, at least a fraction (1023/1024) to the power n of its cross-edge choices satisfy the certificate. A certified graph and its eighty ordered anchors recover the assignment and its cross-edge choices, so there are at most n to the power eighty certified pairs per graph under the chosen anchor rule. This gives the distinct-graph denominator needed to retain exponential decay.

Every independent set has at most four vertices, one per clique at most, so a graph in the class won by fewer cops than its independence number lies in the exceptional set. Every graph in the class avoids an induced nine-cycle because a clique can contain at most two vertices of such a cycle. Transfer to all labeled graphs avoiding an induced nine-cycle additionally needs the Balogh–Butterfield estimate that the fraction outside the four-clique class tends to zero. That estimate and the transfer remain external to this Lean result.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourClique`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.FourCopException`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/FourCliqueCounting.typical_four`
- Dependency: [D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension](CopExtension.md)
