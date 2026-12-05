# The crossing-profile recurrence

## Abstract

The crossing-profile recurrence

**Definition 1.1 (decompose).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.decompose`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.decompose` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

At fixed positive output rank, the number s of minima determines the reduced length n − s. The two inverses recover a primitive or empty parent with exact alphabet one rank smaller. Its degree is n − s for a gap move and n − s − 1 for a split.

**Theorem 1.2 (weight recurrence).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.weight_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.weight_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

In positive degree n the weight of a target profile is the sum of smaller profile weights, once for each gap and split move with the prescribed target degree and profile. The sum groups moves by their positive number s of new minima. Both transitions act on the parent array and the mask or split data.

**Theorem 1.3 (seed weight).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.seed_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.seed_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

The unique degree-zero profile is identically zero and has weight one. Its word has empty exact support.

**Theorem 1.4 (primitive count fibers).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.primitive_count_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.primitive_count_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

The total primitive count at positive degree is the sum of the profile weights. The empty word belongs to the augmented recursive class, so the primitive species has zero structures in degree zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.decompose`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.primitive_count_fibers`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.seed_weight`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence.weight_recurrence`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves](Song1212Moves.md)
