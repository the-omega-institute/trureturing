# Increment–halt certificate data at depth 5

## Abstract

Packed increment-halt certificate inputs at depth 5.

The certificate decoder addresses each bucket by compiler phase.

**Definition 1.1 (Packed quadratic frontier pairs by phase).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05.pairWords05`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05.pairWords05` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The replay decoder reads the words in bucket and index order. Each use of these words in a check recomputes the relevant transition.

**Definition 1.2 (Packed dominator hints by phase).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05.hintWords05`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05.hintWords05` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The replay decoder reads the words in bucket and index order. Each use of these words in a check recomputes the relevant transition.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05.hintWords05`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth05.pairWords05`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61IncHaltPeriods](../Q61IncHaltPeriods.md)
