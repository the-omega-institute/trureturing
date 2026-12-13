# The reversible patrol game

## Abstract

On a finite connected graph, Kowal's game uses an announced patrol, a blind cop, and a robber policy based on observed play.

**Definition 1.1 (Sure capture at a given radius).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.SureAt`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.SureAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wit Kowal (2026). *Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees*. DOI: [10.48550/arXiv.2612.04414](https://doi.org/10.48550/arXiv.2612.04414). URL: <https://arxiv.org/abs/2612.04414v3>.

*Commentary.*

On a finite connected graph, a single legal trace along the announced walk must capture every legal robber policy from every starting vertex. The cop starts at index zero. Each cop move stays at the current index or moves one index along the walk. At index zero, the cop can only stay or move forward. The robber moves first. Capture occurs when the graph distance is at most the given radius on placement or after either individual move, including the intermediate state after the robber moves and before the cop moves.

**Definition 1.2 (Almost-sure capture at a given radius).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.AlmostSureAt`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.AlmostSureAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wit Kowal (2026). *Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees*. DOI: [10.48550/arXiv.2612.04414](https://doi.org/10.48550/arXiv.2612.04414). URL: <https://arxiv.org/abs/2612.04414v3>.

*Commentary.*

On a finite connected graph, the cop samples a legal trace along one fixed walk. For each legal robber policy and starting vertex, eventual capture at the given radius has probability one.

**Definition 1.3 (Largest triod size and minimum eccentricity).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.GraphTriodParameters`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.GraphTriodParameters` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wit Kowal (2026). *Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees*. DOI: [10.48550/arXiv.2612.04414](https://doi.org/10.48550/arXiv.2612.04414). URL: <https://arxiv.org/abs/2612.04414v3>.

*Commentary.*

On a finite connected graph, the size is the largest closest-leaf distance among induced triods. The eccentricity uses distances in the connected ambient graph and is minimized over triods attaining that size. Both are zero if no triod exists.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.AlmostSureAt`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.GraphTriodParameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.SureAt`
