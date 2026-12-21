# Paths and block words

## Abstract

Block cursors turn strictly positive words into legal simple H-paths and recover them.

**Definition 1.1 (Paths and block words).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks.pathWordEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks.pathWordEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

A block records a vertical choice and two loss coordinates. The path decoder tracks the initial and final blocks as well as every intermediate step. Both round trips preserve the UD count, vertical count and prescribed final height.

**Definition 1.2 (Initial step of a source path).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks.prependEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks.prependEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

Prepending the initial (1, 1) converts the H-path to a nonempty source D-path.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks.pathWordEquiv`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks.prependEquiv`
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations](MarkedRotations.md)
