# Restoration of an inversion sequence

## Abstract

A Callan slot operation records which zero positions are raised during left growth.

**Theorem 1.1 (Restoration of an inversion sequence).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion.restore_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion.restore_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The low binary word records which zero positions were raised. Its allowed shape determines one Callan slot operation. The operation recovers the mask, and restoring the entries and prepending zero gives another valid inversion sequence.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion.restore_valid`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams](../Callan/Streams.md)
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance](Avoidance.md)
