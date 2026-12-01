# Radix sort and the check of neighbours

## Abstract

Radix sort and the check of neighbours

**Theorem 1.1 (length_srt).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Sort/Radix.length_srt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Sort/Radix.length_srt` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

Records are pairs of a flag (false: entry of the table, true: lookup) and a key of n letters. After one pass for every letter, records with equal keys are neighbours, in the original order. So every lookup has the key of an entry of the table before it if and only if, after sorting, every lookup has the same key as the record before it.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Nc/Sort/Radix.length_srt`
