# Clockwise machines and bi-tag execution

## Abstract

Clockwise instructions translate to bi-tag productions with an exact cost and terminal readout.

**Theorem 1.1 (The cost of one clockwise instruction).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagClockwise.macro_step`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagClockwise.macro_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ring starts immediately after the current state tag. A mixed production writes one or two letters followed by the next tag. Each letter ahead of that tag rotates once, so the segment takes the old ring length plus the number of written letters. The tag then precedes the updated ring at the next head position. This is the translation of Neary and Woods, Four Small Universal Turing Machines, section 2.2, with an exact number of steps for each instruction.

**Theorem 1.2 (Exact observation at every budget).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagClockwise.run_encode`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagClockwise.run_encode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source step implements the letter rotation, table production and terminal rules. Charge one unit for each rotation and mixed production and one unit to read the terminal tag. At every budget the clockwise run and the corresponding bi-tag run agree on whether they have returned an observation. A returned bi-tag word is the terminal state tag followed by the entire head-relative ring. The decoder reads that word alone. The costs measured here are steps of the abstract bi-tag system.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagClockwise.macro_step`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagClockwise.run_encode`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
