# Recursive H-path correspondence

## Abstract

The three insertion rules give inverse maps between avoiding sequences and source paths.

**Definition 1.1 (Recursive H-path correspondence).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths.sequencePathEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths.sequencePathEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

Removing the maximum recovers the preceding sequence and the terminal step or step pair. The inverse implements all three insertion rules. For a nonempty sequence the resulting H-path has n − 1 steps, m − 1 UD steps, and height t when rank t is specified.

**Definition 1.2 (Recursive D-path correspondence).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths.sequenceDPathEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths.sequenceDPathEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

For nonempty sequences the H-path is preceded by the initial (1, 1) step. The empty H-path decodes to the sequence [0]. The separate D-path maps send the empty sequence to the empty path and back.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths.sequenceDPathEquiv`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths.sequencePathEquiv`
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics](SequencePathStatistics.md)
