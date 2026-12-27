# Finite representatives of native tapes

## Abstract

Finite list tapes denote native TM0 tapes and respect loading and instructions.

The ring simulation represents the head and both blank-extended sides using finite lists with the nearest neighbors first. Moving into an empty side supplies the default blank.

**Theorem 1.1 (Loading agrees with the native tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Tape.denote_load`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Tape.denote_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every inhabited tape alphabet and every input list, denoting the finite tape loaded using the default blank gives the native tape initialized on that list.

**Theorem 1.2 (The finite tape respects every native instruction).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Tape.denote_act`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Tape.denote_act` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every inhabited tape alphabet, finite tape and native instruction, denoting the updated finite tape gives the result of performing that instruction on the original native tape. This includes writing a symbol and moving in either direction, including moving into a previously implicit blank.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Tape.denote_act`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Tape.denote_load`
