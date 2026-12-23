# Weighted schedules of the two factors

## Abstract

Scheduling the two factors gives the threshold statistic of the graft.

**Definition 1.1 (Slots in the factor schedule).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.readSlot`

*Formalization.* `D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.readSlot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Find the active tree with the given label. Return its one-based slot, the number of its children and the forest obtained by replacing the tree by those children. In a concatenation, right slots have an offset equal to the left forest length.

**Theorem 1.2 (Weighted schedules of the two factors).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.weight_append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.weight_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Associate expansion operations to their labels in a sorted schedule. The weights depend on the label cutoff and the chosen slot. The split formula tracks exactly which expansions belong to each factor.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.readSlot`
- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics.weight_append`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeGrafting](TreeGrafting.md)
