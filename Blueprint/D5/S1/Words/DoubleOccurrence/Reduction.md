# Maximal Pair Deletion

## Abstract

Deleting a maximal mate pair characterizes recurrence index two.

**Theorem 1.1 (A maximal first step).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Reduction.indexTwo_iff_maximal_pair`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Reduction.indexTwo_iff_maximal_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A reduction pair extends to a maximal pair of joined intervals. Enlarging the first step filters both copies of the whole pattern that remains, and filtering commutes with reversal.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/Reduction.indexTwo_iff_maximal_pair`
- Dependency: [D5/S1/Words/DoubleOccurrence/Structure](Structure.md)
