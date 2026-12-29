# The decreasing-pattern cutoff

## Abstract

A single cycle that avoids 1432 in every rotation has no one-line decreasing subsequence of length five or more.

**Theorem 1.1 (No decreasing subsequence of length at least five).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff.avoidsDecreasing_ge_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff.avoidsDecreasing_ge_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any single-cycle permutation that avoids 1432 in every rotation and any k at least five, its one-line form avoids the decreasing pattern of length k.

A decreasing subsequence would give successor edges with increasing source labels and decreasing destination labels. In a two-block word, such edges can use each block interior, the edge across the cut, and the return edge at most once. In a value shuffle, ordinary edges in such a sequence have strictly increasing ranks, obtained by adding one for a high source and one for a low destination. The return edge supplies at most one further edge.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherDecreasingCutoff.avoidsDecreasing_ge_five`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherAvoiderClassification](ArcherAvoiderClassification.md)
