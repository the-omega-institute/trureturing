# Run starts and the binomial transform

## Abstract

Run starts and the binomial transform

**Definition 1.1 (runsEquiv).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.runsEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.runsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

On a chain with one initial position and n subsequent positions, retain the first position of each run. The resulting letters give a primitive avoider on the run starts. Expand each letter over the positive interval up to the next start, keeping exact support.

**Theorem 1.2 (binomial transform).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.binomial_transform`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.binomial_transform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For n at least zero, the number of general avoiders of length n + 1 is the sum over j from zero to n of binomial(n, j) times the primitive count of length j + 1.

**Theorem 1.3 (general count zero).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.general_count_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.general_count_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

The unique general 1212-avoider of length zero is the empty word with exact alphabet of size zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.binomial_transform`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.general_count_zero`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs.runsEquiv`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence](Song1212Recurrence.md)
