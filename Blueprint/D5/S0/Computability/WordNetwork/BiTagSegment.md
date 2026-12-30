# Finite runs of the six-state word tape

## Abstract

Rows of the fixed six-state table replay against the complete word tape.

**Theorem 1.1 (Checking one row against the current scan).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSegment.rowTick_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSegment.rowTick_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A row records the original state, scanned word, next state and operation. The fixed table supplies both instruction words. Validating the four fields and decoding the two instruction words gives exactly the local tick.

**Theorem 1.2 (A continuing prefix follows the tape transitions).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_prefix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSegment.replay_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each row of a prefix performs one tape transition using the selected instruction. The result includes the entire left and right lists and the new state.

**Theorem 1.3 (The last row gives the first halt).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_first_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSegment.replay_first_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fuel equal to the number of rows returns the decision and the complete tape. One less fuel yields no result.

**Theorem 1.4 (Joining two finite segments).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_append`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSegment.replay_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A continuing segment hands the complete final configuration to the following segment. A terminating segment admits only an empty continuation.

**Theorem 1.5 (Rows for an actual continuing prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_of_prefix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSegment.replay_of_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every fixed finite sequence of successful transitions yields exactly one row per transition and recovers its final configuration.

**Theorem 1.6 (Rows for an actual first halt).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_of_first_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSegment.replay_of_first_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A run that first halts at the given fuel yields a terminal segment of that length, with the same decision and full tape.

The named finite acceptance instance starts in state four on a single one. It writes zero and moves left, then halts true after scanning the inserted blank. The terminal right tape contains that explicit blank followed by the zero; one less tick has no result.

Identical rows can leave different tapes. With an empty right list, state zero scans blank, writes a separator at the scanned position and moves left. An empty left list and a left list with a single bit give different new right lists.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_append`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_first_halt`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_of_first_halt`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_of_prefix`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSegment.replay_prefix`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSegment.rowTick_iff`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
