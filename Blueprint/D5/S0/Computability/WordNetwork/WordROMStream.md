# Bounded replay from the original two-word ROM

## Abstract

Bounded replay from the original two-word ROM

Each state contributes the four possible scanned-symbol rows in order. Each row contains its original two words. The replay checks state and symbol bounds, decodes the selected row and performs the original local tape update.

**Theorem 1.1 (Preserve the complete result at each fuel).**

Lean statement: `D5/S0/Computability/WordNetwork/WordROMStream.execute_eq`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/WordROMStream.execute_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite word-network program, input configuration and natural fuel, replay from its flattened two-word ROM is exactly the original bounded run. This includes exhaustion, faults and both halt decisions with the complete two-sided tape.

The equality compares executions of the logical word network. The physical machine requires a separate compilation and timing argument.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/WordROMStream.execute_eq`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
