# Ballot reflection

## Abstract

Reflection pairs negative labels with excluded positive labels, and finite cancellation removes a common summand.

**Definition 1.1 (Ballot reflection).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels.negativeBallotEquiv`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels.negativeBallotEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

For (r + 1)L ≤ U + 1, the forward map exchanges a step with a star. The inverse removes the star at the first global minimum and recovers the colour from the drop in the running minimum. This identifies negative labels with excluded zero-mark positive labels.

**Definition 1.2 (Cancellation of a finite common summand).**

Lean statement: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels.sumRemoveFin`

*Formalization.* `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels.sumRemoveFin` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Soon-Yi Kang; Sangwook Kim; Seonkyung Kim; Seunghyun Seo (2026). *(102, 000)-avoiding inversion sequences: Bijections with 4-ary trees and refined enumeration*. DOI: [10.48550/arXiv.2612.03228](https://doi.org/10.48550/arXiv.2612.03228). URL: <https://arxiv.org/abs/2612.03228v1>.

*Commentary.*

Deleting each common label in a finite enumeration bypasses that label in both directions. Each deletion preserves both inverse laws.

## References

- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels.negativeBallotEquiv`
- Truth anchor: `D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels.sumRemoveFin`
- Dependency: [D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SignedWords](SignedWords.md)
