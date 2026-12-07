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

Let a simple graph on a nonempty vertex type have an assignment to k clique parts. For every natural number m smaller than k, including zero, suppose that for every placement of m cops, every robber vertex distinct from all cop positions, and every part unoccupied by the cops, the robber can stay put or follow one edge to a vertex in that part. At that vertex no cop can capture on its next move.

The graph is connected. With zero cops, extension gives a legal step from any vertex to every part. In particular each part contains a vertex. To reach a given vertex, first step into its part, then use the clique property to reach it.

For every natural number m, a team of size m can force finite-horizon capture exactly when m is at least k. After a smaller team's initial placement, extension into an unoccupied part gives a safe robber start. At each round, safety prevents immediate capture, and extension after the cop moves restores safety. Induction rules out capture within every finite horizon. A large enough team puts one cop in each part and places any extra cops at a fixed vertex. The cop in the robber's part can capture within one move.

The need for each hypothesis follows directly from the definitions. With one part on an empty vertex type, the clique and extension conditions hold vacuously, while connectedness requires a vertex. With one part on two nonadjacent vertices, extension holds by staying put against zero cops, while the graph is disconnected. With two singleton parts on two adjacent vertices, the parts are cliques and one cop wins, so the threshold can fail without extension.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.CanForceCapture`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.connected_and_capture_iff`
