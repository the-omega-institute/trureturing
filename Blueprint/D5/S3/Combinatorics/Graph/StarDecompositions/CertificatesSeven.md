# Score certificates for seven

## Abstract

Score certificates for seven.

**Theorem 1.1 (Checked score rows at k equal to 7).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesSeven.checked7`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesSeven.checked7` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k equal to 7, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 8 and 13 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesSeven.checked7`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker](ScoreChecker.md)
