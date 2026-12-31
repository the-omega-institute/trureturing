# Object code for a selected two-word instruction

## Abstract

Object code for a selected two-word instruction

The input has five numbers in order. They are the number of states, the current state, the scanned symbol and the two words of the selected instruction. The fixed code checks state first and scanned symbol second, then decodes the supplied row.

**Theorem 1.1 (Read the action or the first fault).**

Lean statement: `D5/S0/Computability/WordNetwork/WordROMDispatch.dispatch_eval`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/WordROMDispatch.dispatch_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every state count and four input words, the code returns a state fault if the state lies outside that count, and otherwise a symbol fault if the scanned symbol is outside the four-symbol alphabet. Given both valid fields, the code returns the action read by the original row decoder. Malformed rows, accepting and rejecting halts, and moves with destination, symbol and direction each have distinct encodings.

The caller supplies the row. The code covered here does not perform indexing or alter the tape.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/WordROMDispatch.dispatch_eval`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagCodePrimitives](BiTagCodePrimitives.md)
- Dependency: [D5/S0/Computability/WordNetwork/Tape](Tape.md)
