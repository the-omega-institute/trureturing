# Sharing the two subtree scans

## Abstract

One shared SK control loop has a checked four-symbol quotient on a home tape.

The control graph first labels the postfix input and descends to a selected application. Both K and S use the same two subtree scans. A return bit in register three selects the next operation. For annotations, two or three pending positions let a single scan consume the entire group.

The machine restores packet order after either a contraction or a normal result. A bit distinguishes the return to the label scan from a successful halt. These transfers and decisions are counted by the same machine as the rewrite.

Each retained control row is checked on blank, both bits and separator. The class representative has the same halt bit or the same write, move and successor class. The word network has 3,596 states with four two-word entries per state.

**Theorem 1.1 (Whole-tape agreement from the home tape).**

Lean statement: `D5/S0/Rewriting/TypedSKSharedLoop.loop_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSharedLoop.loop_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any input word and any physical fuel, the network and the uncompressed tape controller give identical observations after encoding the entire tape. This includes fuel exhaustion. Whenever the stack program has halted, the stated sufficient budget guarantees the same decision and the output of register zero. The starting tape already holds the five encoded registers.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKSharedLoop.loop_run`
- Dependency: [D5/S0/Computability/BinaryMachine/ControlQuotient](../Computability/BinaryMachine/ControlQuotient.md)
- Dependency: [D5/S0/Computability/BinaryMachine/StackSimulation](../Computability/BinaryMachine/StackSimulation.md)
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](../Computability/WordNetwork/Simulation.md)
- Dependency: [D5/S0/Rewriting/TypedSKLocate](TypedSKLocate.md)
- Dependency: [D5/S0/Rewriting/TypedSKSharedQuotientData](TypedSKSharedQuotientData.md)
- Dependency: [D5/S0/Rewriting/TypedSKTokenTurn](TypedSKTokenTurn.md)
