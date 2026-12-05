# Score certificates for four through six

## Abstract

Score certificates for four through six.

**Theorem 1.1 (Checked score rows at k equal to 4).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked4`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked4` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k equal to 4, a part list in the corresponding batch has a successful score certificate whenever its total order lies between 3 and 15 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row.

**Theorem 1.2 (Checked score rows at k equal to 5).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked5`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked5` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k equal to 5, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 6 and 9 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row.

**Theorem 1.3 (Checked score rows at k equal to 6).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked6`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked6` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k equal to 6, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 7 and 11 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked4`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked5`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.checked6`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker](ScoreChecker.md)
