# The two primitive moves

## Abstract

The two primitive moves

**Definition 1.1 (GapMove).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.GapMove`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.GapMove` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Choose one first gap and finitely many distinct later gaps whose crossing thresholds are at most the first gap. The strictly increasing gap list encodes the selected set.

**Definition 1.2 (SplitMove).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.SplitMove`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.SplitMove` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Choose a positive position t and duplicate its letter. The first new minimum occupies the gap between the two copies. Further chosen gaps b are original gaps at or after t with threshold strictly below t. The gap corresponding to b = t lies immediately after the right copy.

**Definition 1.3 (reducedEmptyEquiv).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.reducedEmptyEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.reducedEmptyEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

An empty reduced chain has only the gap branch. Its only possible occupied gap is zero.

**Definition 1.4 (reducedCasesEquiv).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.reducedCasesEquiv`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.reducedCasesEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

A reduced word either has unequal neighbors or has a single flat at the first occupied gap. In the second case keep the left copy and collapse the right one. Duplicating that position and restoring the mask inverts the collapse.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.GapMove`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.SplitMove`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.reducedCasesEquiv`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1212Moves.reducedEmptyEquiv`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1212Minimum](Song1212Minimum.md)
