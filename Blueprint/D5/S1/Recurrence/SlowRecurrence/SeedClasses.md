# Stable winning classes of recurrence seeds

## Abstract

Bounded seeds are classified by the index modulo four.

**Definition 1.1 (M).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.M`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedClasses.M` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.2 (residue).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.residue`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedClasses.residue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.3 (QWinnerAt).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.QWinnerAt`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedClasses.QWinnerAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.4 (Comparison of maximum indices).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.qWinnerAt_iff_max_compare`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedClasses.qWinnerAt_iff_max_compare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

A winner at t has Q maximum t+1 and P maximum at most t+1, so equality is included.

**Definition 1.5 (seedValue).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.seedValue`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedClasses.seedValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.6 (winningValues).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.winningValues`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedClasses.winningValues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.7 (W).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.W`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedClasses.W` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.8 (Winning seed test).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.mem_winningSeeds`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedClasses.mem_winningSeeds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Membership unpacks the positive seed sum, the legal first-seed interval, and the residue comparison.

**Theorem 1.9 (Exact critical values at a stable index).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.mem_winningValues`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedClasses.mem_winningValues` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

At t at least eight the winners with Q maximum t+1 are exactly the values in the finite set of winning seeds.

## References

- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.M`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.QWinnerAt`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.W`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.mem_winningSeeds`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.mem_winningValues`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.qWinnerAt_iff_max_compare`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.residue`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.seedValue`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedClasses.winningValues`
- Dependency: [D5/S1/Recurrence/SlowRecurrence/SeedArithmetic](SeedArithmetic.md)
