# Clean handshake schedules

## Abstract

Finite clean handshake schedules and their label traces.

**Definition 1.1 (Finite handshake schedule).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Model.Schedule`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/Model.Schedule` (`✓ std3`).

*Citation.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

A finite simple graph prescribes the unordered player pairs. A schedule has one slot per edge, with a unique slot covering each edge. Each move gives the inside oriented side of each worn glove.

**Definition 1.2 (Set-union transition).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Model.Transition`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/Model.Transition` (`✓ std3`).

*Citation.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

Directly touched sides gain the touching player's label. A two-glove move takes the union of the outside labels on both outside sides. Sides outside the move retain their labels. If the two inside sides are opposite sides of the same glove, all of the equations apply simultaneously.

**Definition 1.3 (Clean trace).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Model.CleanTrace`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/Model.CleanTrace` (`✓ std3`).

*Citation.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

Every side starts with the empty set. The labels obey every step equation, and before a direct touch the labels on that side must be a subset of the touching player's singleton.

**Definition 1.4 (Used-glove cost).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Model.cost`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/Model.cost` (`✓ std3`).

*Citation.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

Count the physical gloves appearing in the moves, with each glove counted once.

**Theorem 1.5 (Direct-touch ownership).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Model.touch_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/Model.touch_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

Any two direct touches of one oriented side have the same player. A label added by a direct touch persists and prevents a different player from directly touching that side later.

## References

- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Model.CleanTrace`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Model.Schedule`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Model.Transition`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Model.cost`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Model.touch_unique`
