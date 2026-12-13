# The reversible patrol game

## Abstract

Kowal's game uses an announced patrol, a blind cop, and an observable robber policy.

**Definition 1.1 (Sure capture at a given radius).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.SureAt`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.SureAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wit Kowal (2026). *Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees*. DOI: [10.48550/arXiv.2612.04414](https://doi.org/10.48550/arXiv.2612.04414). URL: <https://arxiv.org/abs/2612.04414v3>.

*Commentary.*

A single legal trace along a fixed walk must capture every legal robber policy from every starting vertex. The robber moves first. Separation is tested on placement and after both moves in each round.

**Definition 1.2 (Almost-sure capture at a given radius).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.AlmostSureAt`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.AlmostSureAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wit Kowal (2026). *Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees*. DOI: [10.48550/arXiv.2612.04414](https://doi.org/10.48550/arXiv.2612.04414). URL: <https://arxiv.org/abs/2612.04414v3>.

*Commentary.*

The cop samples a legal trace along one fixed walk. Each robber policy and starting vertex has a probability-one event of eventual capture.

**Definition 1.3 (Largest triod size and minimum eccentricity).**

Lean statement: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.GraphTriodParameters`

*Formalization.* `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.GraphTriodParameters` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Wit Kowal (2026). *Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees*. DOI: [10.48550/arXiv.2612.04414](https://doi.org/10.48550/arXiv.2612.04414). URL: <https://arxiv.org/abs/2612.04414v3>.

*Commentary.*

The size is the largest closest-leaf distance among induced triods. The eccentricity is minimized over those attaining that size. Both are zero if no triod exists.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.AlmostSureAt`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.GraphTriodParameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.SureAt`
