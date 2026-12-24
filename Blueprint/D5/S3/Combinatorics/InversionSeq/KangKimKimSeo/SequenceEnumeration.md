# Marked ranked sequences and unsigned labels

## Abstract

Marked avoiding inversion sequences have unsigned binomial labels and the two counts follow by cardinality.

**Definition 1.1 (Marked ranked sequences and unsigned labels).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceLabels`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceLabels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

For 0 < m, m ≤ n ≤ 2m and t ≤ n − m, the equivalence sends the fibre of rank t with a position in Fin(m + 1) to the surviving ranked labels. Both inverse laws are verified.

**Definition 1.2 (Marked unranked sequences and unsigned labels).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceLabels`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceLabels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

For 0 < m and m ≤ n ≤ 2m, the equivalence sends the unranked fibre with a position in Fin(m + 1) to the surviving unranked labels.

**Definition 1.3 (Unsigned equivalence on every fibre).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.sequenceLabelsEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.sequenceLabelsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

For all natural n and m and each optional rank, the exact sequence fibre times Fin(m + 1) is equivalent to its unsigned label type. If any bound fails both fibres are empty. At n = m = 0, the rank-zero and unranked fibres are singletons and a positive-rank fibre is empty.

**Theorem 1.4 (Cardinality at a fixed rank).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceCount` (`✓ std3`). ∎

*Resolves.* `Problems/kang-kim-kim-seo-2026-bijective-enumeration` (proved) by `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceCount` and `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceCount`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kang-kim-kim-seo-2026-bijective-enumeration","declaration_gid":"D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceCount","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kang-kim-kim-seo-2026-bijective-enumeration","declaration_gid":"D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceCount","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

Under m ≤ n ≤ 2m and t ≤ n − m, set L = n − m − t − 2j and U = n + m − t − j − 1. Sum choose(n − m + 1, j) times [(t + 1) choose(U, L) − 2 choose(U, L − 1)] for 0 ≤ j ≤ floor((n − m − t)/2). Multiply by choose(m + 1, 2m − n) and divide by m + 1. The L = 0 negative term is zero, and the origin gives one by the source convention choose(−1, 0) = 1.

**Theorem 1.5 (Cardinality over all ranks).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

Under m ≤ n ≤ 2m, sum choose(n − m + 1, j) times [choose(n + m − j, 2m + j) − choose(n + m − j, 2m + j + 1)] for 0 ≤ j ≤ floor((n − m)/2). Multiply by choose(m + 1, 2m − n) and divide by m + 1. The marked factor establishes exact division, and the unranked empty fibre has count one.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceCount`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.rankedSequenceLabels`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.sequenceLabelsEquiv`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceCount`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration.unrankedSequenceLabels`
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths](RecursivePaths.md)
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics](SequencePathStatistics.md)
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres](UnsignedFibres.md)
