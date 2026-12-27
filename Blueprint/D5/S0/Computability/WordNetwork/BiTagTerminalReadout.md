# Read the complete terminal tape of the bi-tag machine

## Abstract

Recover bi-tag data from a delimited terminal tape with ordinary or extended letter blocks.

**Theorem 1.1 (Read a letter in either representation).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.readLetter_length`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.readLetter_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A normal letter has length eight times its index plus three. An extended letter has the additional alphabet offset and remainder five. Dividing by eight and testing the range recovers the same letter in both cases.

**Theorem 1.2 (Read back a delimited terminal payload).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.decode_terminal`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.decode_terminal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoder scans from the far end and consumes the final three zero bits. Each preceding letter block is read at its delimiter. The paired delimiter separates the payload from the program text. The returned tag is the distinguished last tag. The proof requires the stated tape shape.

**Theorem 1.3 (Preserve terminal observations on the word tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.word_observation_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.word_observation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the same fuel, the compiled word table and the original machine give the same decoded payload whenever the readout succeeds. This uses the entire tape encoding and does not assume that every source dataword reaches a terminal layout.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.decode_terminal`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.readLetter_length`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTerminalReadout.word_observation_iff`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
