# Deleting a Paired Block

## Abstract

Deleting a paired block from an expansion realizes the reduced word.

**Theorem 1.1 (The mate map after deletion).**

Lean statement: `D5/S1/Words/DoubleOccurrence/TemplateDeletion.realizes_deletedWord`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/TemplateDeletion.realizes_deletedWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Remove both slots of one pair and keep the remaining slots in order. Relabeling their positions gives the mate map of the reduced word.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/TemplateDeletion.realizes_deletedWord`
- Dependency: [D5/S1/Words/DoubleOccurrence/Leximin](Leximin.md)
