# Lexicographic exchange for the singleton atoms

## Abstract

Lexicographic exchange for the singleton atoms.

**Theorem 1.1 (An adjacent descent supplies an earlier atom).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms.r2_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms.r2_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For positive ground size, the atoms above the new bottom are the orders of the singleton blocks, indexed by permutations.

Two distinct permutations below a common coarsening differ within one of its blocks. If the first permutation is lexicographically earlier, the second has an adjacent descent within a common block. Swap this descent and merge a run of d + 1 blocks that contains it. The resulting cover of the second atom lies below the common coarsening and above an earlier atom.

For an artificial top the same swap works when a legal run exists. When no legal run exists the artificial top covers both singleton atoms directly.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneAtoms.r2_partition`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals](../../Geometry/Permutohedra/RossiBottomIntervals.md)
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion](RemainderOneCompletion.md)
