# Cop–robber escape on clique partitions

## Abstract

A robber extension property gives connectivity and determines exactly which cop team sizes can win.

**Definition 1.1 (Finite-horizon capture).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

For a natural number of cops, there is one initial placement such that for every initial robber vertex some finite capture horizon succeeds. All cops move simultaneously before the robber. Each player may pass or follow an edge. Capture occurs when a cop occupies the robber's vertex.

**Theorem 1.2 (Connectivity and the winning team threshold).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_capture_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_capture_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Clow and Imed Zaguia (2025). *Cops and Robbers, Clique Covers, and Induced Cycles*. DOI: [10.48550/arXiv.2507.14321](https://doi.org/10.48550/arXiv.2507.14321). URL: <https://arxiv.org/abs/2507.14321v1>.

*Commentary.*

Let a simple graph with at least one vertex have an assignment to clique parts. Suppose that for each smaller cop team, each placement, each robber vertex distinct from all cop positions, and each part unoccupied by the cops, the robber can reach a vertex of that part at which no cop can capture on its next move.

The graph is connected. With no cops, the extension property lets a vertex reach every part in at most one move, so every part is occupied by a vertex. Each part is a clique.

A team can force finite-horizon capture exactly when its size is at least the number of parts. A smaller team leaves a part unoccupied, and induction on the capture horizon preserves the robber's escape. A large enough team puts one cop in each part and places any extra cops at a fixed vertex. The cop in the robber's part can capture on the first move.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_capture_iff`
