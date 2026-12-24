# Surviving labels

## Abstract

The unsigned equivalence works at fixed south-step count. The labels carry position tags from the word obtained by undoing the marked rotation.

**Definition 1.1 (Surviving labels).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres.restrictedLabelsEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres.restrictedLabelsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

After pairing the negative labels and cancelling the common family, the surviving labels have a nonzero mark or satisfy the ballot restriction. The tags record the vertical positions and the subset of south positions in that unrotated word.

**Theorem 1.2 (Cardinality of surviving labels).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres.survivingLabels_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres.survivingLabels_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

For positive mark count and the ballot size bound, the cardinality is the positive-label count minus the negative-label count. When L = 0 the negative family is empty.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres.restrictedLabelsEquiv`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres.survivingLabels_card`
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels](BallotLabels.md)
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics](SequencePathStatistics.md)
