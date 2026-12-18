# Last-position decomposition of 1112 avoidance

## Abstract

Last-position decomposition of 1112 avoidance

**Definition 1.1 (The two branches at the last rank).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Last.lastPositionDecomposition`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song101Last.lastPositionDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Fix the length n + 1 and the exact maximum k. For each last rank a, the mask selects the old positions of smaller rank. Those positions give a small-block word on a ranks. On the complement, ranks start at a + 1 when the last position is a singleton and at a when it rejoins the first upper block. The inverse restores the old positions and appends a.

The containment test splits into the small-block condition below the cut and 1112 avoidance above it. The upper word in the joining branch has positive rank and is surjective, so its first block has a position. The two upper grades are k − a − 1 and k − a. This is the exact-grade form of Song §6.

**Theorem 1.2 (The binomial convolution).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Last.count1112_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Last.count1112_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Count the two fibers at each a and group masks by size j. Choosing a mask has multiplicity binomial(n, j). The number of objects on the mask is the small-block count at length j and grade a. The sum on the complement has length n − j and the two upper grades.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Last.count1112_succ`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Last.lastPositionDecomposition`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation](MaximumAvoidanceRefutation.md)
