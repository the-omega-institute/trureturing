# Marked rotations

## Abstract

Positive cyclic words carry their starting positions through the rotation equivalence.

**Definition 1.1 (Marked rotations).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations.rotationEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations.rotationEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

The source pairs each cyclic word with a start satisfying strict positivity of every nonempty prefix. The target pairs a positive word with a position. Keeping that position preserves multiplicity even when the word is periodic.

**Theorem 1.2 (Number of admissible starts).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations.starts_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations.starts_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

When the total increment is the positive integer h and each increment is at most one, there are h admissible starting positions.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations.rotationEquiv`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations.starts_card`
