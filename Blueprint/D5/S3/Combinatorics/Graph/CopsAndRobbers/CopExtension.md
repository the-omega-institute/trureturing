# Cop–robber escape on clique partitions

## Abstract

A robber extension property gives connectivity and excludes winning placements with fewer cops than clique parts.

**Definition 1.1 (Finite-horizon capture).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

For a natural number of cops, there is one initial placement such that for every initial robber vertex some finite capture horizon succeeds. All cops move simultaneously before the robber. Each player may pass or follow an edge. Capture occurs when a cop occupies the robber's vertex.

**Theorem 1.2 (Connectivity and escape from smaller teams).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_no_small_capture`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_no_small_capture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

Let a simple graph have a surjective assignment to a positive number of clique parts. Suppose that for each smaller cop team, each placement, each robber vertex distinct from all cop positions, and each part unoccupied by the cops, the robber can reach a vertex of that part at which no cop can capture on its next move.

The graph is connected, and no smaller cop team can force capture in the finite-horizon game. With no cops, the extension property lets a vertex reach any part in at most one move. Within a part every pair of distinct vertices is adjacent. For a smaller team some part is unoccupied, and induction on the capture horizon preserves the robber's ability to escape.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_no_small_capture`
