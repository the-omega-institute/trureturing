# Slots in the factor schedule

## Abstract

The canonical cut identifies left and right expansion slots.

**Definition 1.1 (Slots in the factor schedule).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/SlotSplit.readSlot`

*Formalization.* `D5/S3/Combinatorics/Permutation/LinFu/Callan/SlotSplit.readSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Find the active tree with the given label. Return its one-based slot, the number of its children and the forest obtained by replacing the tree by those children. In a concatenation, right slots have an offset equal to the left forest length.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/SlotSplit.readSlot`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/Trees](Trees.md)
