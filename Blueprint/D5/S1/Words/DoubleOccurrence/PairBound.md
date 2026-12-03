# The Four-Pair Bound

## Abstract

A word of recurrence index two has at most four maximal mate pairs.

**Theorem 1.1 (At most four maximal pairs).**

Lean statement: `D5/S1/Words/DoubleOccurrence/PairBound.indexTwo_pairClasses_le_four`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/PairBound.indexTwo_pairClasses_le_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting the two blocks creates at most two new positional adjacencies. A newly joined pair of mate edges uses at least one such adjacency. Joining the surviving classes into one therefore leaves at most three old classes.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/PairBound.indexTwo_pairClasses_le_four`
- Dependency: [D5/S1/Words/DoubleOccurrence/Reduction](Reduction.md)
