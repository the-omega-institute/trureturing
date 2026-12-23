# Counting legal threshold transitions

## Abstract

Counting legal threshold transitions.

**Theorem 1.1 (Preserving or lowering a first repeat).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song1122Masks.insertionCount_repeat`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song1122Masks.insertionCount_repeat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

For a reduced word with a repeat, partition the legal position masks by the location of the relocated old repeat. The new repeat either occurs at that position or is the second new maximum at an earlier position.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song1122Masks.insertionCount_repeat`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1122](Song1122.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1122Atom](Song1122Atom.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1122Blocks](Song1122Blocks.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1122Integral](Song1122Integral.md)
