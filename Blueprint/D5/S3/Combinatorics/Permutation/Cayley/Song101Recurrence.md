# Exact-grade recurrence for the triple-letter patterns

## Abstract

Exact-grade recurrence for the triple-letter patterns

**Theorem 1.1 (The 1112 recurrence from the last rank).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence.count1112_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence.count1112_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

If the last position carries the minimum, the rank-zero prefix of the last-position decomposition has empty mask. Its two upper counts are at grades k and k + 1. If the minimum is earlier, there are exactly one or two minimum positions. Three would form an occurrence with the final larger letter.

Deleting the earlier minimum leaves a smaller 1112 avoider. The inverse restores the minimum on a mask avoiding the last position. Counting the two mask sizes gives the binomial weights and produces the stated recurrence at output length n + 2 and grade k + 1.

**Theorem 1.2 (Agreement at every length and exact maximum).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence.native_exact_maximum_1112_eq_1121`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence.native_exact_maximum_1112_eq_1121` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

The independent recurrences agree. Lengths zero and one have matching underlying words because no length-four occurrence fits, and positive length at grade zero is empty. Strong induction gives equality of the counts at every pair. The native count is the cardinal of the surjective words passing the scattered avoidance test.

Song’s Corollary 9.2 already yields this equality from ordinary-word equivalence and binomial inversion. The proof here compares the two graded decompositions.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence.count1112_recurrence`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence.native_exact_maximum_1112_eq_1121`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1015](Song1015.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song101Last](Song101Last.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song101Minimum](Song101Minimum.md)
