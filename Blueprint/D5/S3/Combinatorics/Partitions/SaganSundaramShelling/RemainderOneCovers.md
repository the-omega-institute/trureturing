# Covers in the remainder-one ordered-partition poset

## Abstract

Covers in the remainder-one ordered-partition poset.

**Theorem 1.1 (Covers are single legal runs of merges).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers.covBy_iff_merge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers.covBy_iff_merge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

The native order is adjacent coarsening of ordered partitions of Fin n. Each block has cardinality congruent to one modulo the positive integer d.

In a common coarsening each resulting block comes from a consecutive fiber. Since the original blocks all have size one modulo d, the coarse block does too exactly when its fiber has size one modulo d.

A cover merges d + 1 consecutive blocks into one. Every strict coarsening merges some fiber of at least that size, so one legal run can be merged before reaching the prescribed coarsening. Such a merge deletes exactly d cumulative cuts, and distinct starting indices delete different sets of cuts. The starting index of each cover is unique.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCovers.covBy_iff_merge`
- Dependency: [D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions](../../Geometry/Permutohedra/OrderedPartitions.md)
