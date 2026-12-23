# Bounds of the sequence fibres

## Abstract

Removing the maximum preserves validity and exposes the recursion and the length, distinct count and rank bounds.

**Theorem 1.1 (Bounds of the sequence fibres).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics.sequenceBounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics.sequenceBounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

The source imposes the one-based inversion bound, excludes a subsequence a, b, c with b < a < c, and allows each value to occur at most twice. Rank is the first descent position minus the maximum minus one, with a final sentinel. Every fibre satisfies m ≤ n ≤ 2m and every specified rank satisfies t ≤ n − m.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics.sequenceBounds`
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathWordFibres](PathWordFibres.md)
