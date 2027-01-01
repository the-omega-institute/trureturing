# Tape growth at the original machine boundaries

## Abstract

The continuing path determines the exact increase in explicit tape cells.

**Theorem 1.1 (Explicit cells and the balance of moves).**

Lean statement: `D5/S0/Computability/WordNetwork/TapeBoundaryAccounting.tally_account`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TapeBoundaryAccounting.tally_account` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the program, complete initial and final configurations, and the number of continuing ticks. A continuing path of that length reaches the final configuration exactly when the tally returns the same final configuration with its four counts. Each continuing tick contributes at most one counted move, and each insertion at the left edge is counted among the left moves. Count a cell when the machine writes to a scanned square outside the explicit right list. Also count a cell when a left move exposes a blank beyond the explicit left list. Both events happen on a left move from an empty tape. Their sum is exactly the increase in explicit cells over the continuing path. The change in the length of the left list equals the number of right moves minus the number of left moves, with one added for each left move beyond the represented list. For a path ending with an empty left list, this balance bounds its number of continuing ticks from below by the length of the initial left list.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/TapeBoundaryAccounting.tally_account`
- Dependency: [D5/S0/Computability/WordNetwork/Tape](Tape.md)
