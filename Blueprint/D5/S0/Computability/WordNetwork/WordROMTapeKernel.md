# Two-bit stacks for a complete word-network tape move

## Abstract

Two-bit stacks for a complete word-network tape move

The two stacks hold the same nearest-first tape sides as the word network. Each cell occupies exactly two bits, including a blank. The end of a stack can be read as a blank without adding a stored cell.

**Theorem 1.1 (Perform the original move on both stacks).**

Lean statement: `D5/S0/Computability/WordNetwork/WordROMTapeKernel.source_move`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/WordROMTapeKernel.source_move` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every source tape, four-symbol write and direction, the finite TM2 statement takes the input's two-bit projection to the projection of the original tape after that write and move.

**Theorem 1.2 (Recover both legal tape sides).**

Lean statement: `D5/S0/Computability/WordNetwork/WordROMTapeKernel.tapeRails_inj`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/WordROMTapeKernel.tapeRails_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any two tapes whose stored cells use the four legal symbols are equal if their two-bit encodings agree on both sides. This also recovers the exact number of explicit blank cells.

This is the movement part of the interpreter. The opcode, valid tape and source clock are determined by the surrounding stages.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/WordROMTapeKernel.source_move`
- Truth anchor: `D5/S0/Computability/WordNetwork/WordROMTapeKernel.tapeRails_inj`
- Dependency: [D5/S0/Computability/WordNetwork/Tape](Tape.md)
