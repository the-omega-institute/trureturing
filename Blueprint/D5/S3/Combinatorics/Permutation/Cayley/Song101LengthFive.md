# The full exact-maximum equivalence class of 1112

## Abstract

The full exact-maximum equivalence class of 1112

**Theorem 1.1 (A separating coefficient).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.rankAvoiderCount_five_three_eq_137_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.rankAvoiderCount_five_three_eq_137_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

At host length five and exact maximum three, the native avoidance count equals 137 precisely for the eight listed patterns. The finite checker enumerates surjective length-four patterns of each possible rank, uses the verified adjacent-length deletion test on surjective hosts, and checks its Boolean assertion by kernel reduction.

**Theorem 1.2 (Classification among length-four Cayley patterns).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.exact_maximum_equivalent_1112_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.exact_maximum_equivalent_1112_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Acknowledgement.* Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab (2026). *Pattern-avoiding Cayley permutations via combinatorial species*. URL: <https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf>.

*Commentary.*

Agreement with 1112 for every length and exact maximum implies agreement at the separating coefficient, which forces membership in the eight-pattern class. The converse follows from reversal, complementation and the independent graded recurrences. The earlier equivalence follows from ordinary-word equivalence and binomial inversion as in Song’s Corollary 9.2.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.exact_maximum_equivalent_1112_iff`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive.rankAvoiderCount_five_three_eq_137_iff`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation](MaximumAvoidanceRefutation.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song101Last](Song101Last.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry](Song101Symmetry.md)
