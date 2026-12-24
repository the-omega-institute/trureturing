# Reversal and complementation at fixed exact maximum

## Abstract

Reversal and complementation at fixed exact maximum

**Theorem 1.1 (Reverse the host and the pattern).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

Reversing each position set and reversing the index of an occurrence gives an increasing occurrence in the reversed host. The host function remains surjective onto the same ranks. The involution induces an equivalence on the two native avoiding fibers.

**Theorem 1.2 (Complement the host and the pattern).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_complement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

Complementing both alphabets reverses all strict comparisons and preserves ties. Both exact alphabets keep their sizes. Complementation is its own inverse and induces an equivalence on the avoiding fibers.

**Theorem 1.3 (Eight patterns have the same exact-grade counts).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_triplePatterns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_triplePatterns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

The reversal and complementation orbits of 1112 and 1121 give 1112, 1121, 1211, 2111, 2221, 2212, 2122 and 1222. The independent graded recurrences identify the counts of the two representatives. Song’s Corollary 9.2 gives the earlier implication from known word-equivalence.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_complement`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_reverse`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry.rankAvoiderCount_triplePatterns`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation](MaximumAvoidanceRefutation.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence](Song101Recurrence.md)
