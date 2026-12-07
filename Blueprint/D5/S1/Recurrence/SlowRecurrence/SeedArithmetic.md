# Positive walks and bounded recurrence seeds

## Abstract

Positive walk representations and bounds on winning seeds.

**Theorem 1.1 (Stable integer criterion).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.stable_criterion`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.stable_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Solving the adjacent-coefficient representation equation reduces the existence of two positive integers to the sign of its least-residue candidate, including the zero residue case.

**Definition 1.2 (Companion sequence).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.g`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.g` (`✓ std3`).

*Citation.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

The companion sequence has g(0) = 0, g(1) = 1 and the same recurrence as the positive walks.

**Definition 1.3 (Attainment at an index).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.Attains`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.Attains` (`✓ std3`).

*Citation.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

A positive integer walk attains n at index k when k is at least one and the k-th term is n.

**Theorem 1.4 (attains of le).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.attains_of_le`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.attains_of_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.5 (Maximum attainable index).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.MaxIndex`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.MaxIndex` (`✓ std3`).

*Citation.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

The index is attained by a positive walk and bounds every other attainable index for the same value.

**Theorem 1.6 (maxIndex exists).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.maxIndex_exists`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.maxIndex_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.7 (D).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.D`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.D` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.8 (G).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.G`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.G` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.9 (H).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.H`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.H` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.10 (sign).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.11 (sign sq).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign_sq`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.12 (sign cases).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign_cases`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.13 (G closed).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.G_closed`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.G_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.14 (H closed).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.H_closed`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.H_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.15 (p gap).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.p_gap`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.p_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Definition 1.16 (qValue).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.qValue`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.qValue` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.17 (q closed).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_closed`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.18 (p attains iff).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.p_attains_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.p_attains_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.19 (q attains iff).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_attains_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_attains_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.20 (D pos).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.D_pos`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.D_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.21 (q coeff closed).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_coeff_closed`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_coeff_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.22 (Attainment past the product bound).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.positive_coin_of_gap`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.positive_coin_of_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Positive coefficients differing by one represent every integer larger than their product with positive coefficients in the representation.

**Theorem 1.23 (Every winning seed is bounded).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.bounded_seed_coverage`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.bounded_seed_coverage` (`✓ std3`). ∎

*Citation.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

A Q-representation with an oversized positive seed sum yields a positive P-representation one index later.

**Definition 1.24 (BoundedSeed).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.BoundedSeed`

*Formalization.* `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.BoundedSeed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.25 (q size bounds).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_size_bounds`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_size_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Supporting declaration for the proof of the full critical-set count.

**Theorem 1.26 (Exact Q maximum for bounded seeds).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_bounded_max`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_bounded_max` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

A bounded positive Q-seed representation has maximum index t+1.

**Theorem 1.27 (Separation of bounded seeds).**

Lean statement: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_bounded_injective`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_bounded_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohsen Aliabadi (2026). *Boundary phenomena for slow recurrences: finite and infinite critical sets*. DOI: [10.48550/arXiv.2611.05424](https://doi.org/10.48550/arXiv.2611.05424). URL: <https://arxiv.org/pdf/2611.05424v1>.

*Commentary.*

Equality of two bounded seed values forces equal indices and equal ordered pairs.

## References

- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.Attains`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.BoundedSeed`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.D`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.D_pos`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.G`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.G_closed`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.H`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.H_closed`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.MaxIndex`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.attains_of_le`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.bounded_seed_coverage`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.g`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.maxIndex_exists`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.p_attains_iff`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.p_gap`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.positive_coin_of_gap`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.qValue`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_attains_iff`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_bounded_injective`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_bounded_max`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_closed`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_coeff_closed`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.q_size_bounds`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign_cases`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.sign_sq`
- Truth anchor: `D5/S1/Recurrence/SlowRecurrence/SeedArithmetic.stable_criterion`
