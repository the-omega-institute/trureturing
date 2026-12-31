# Resource bounds for a growing word tape

## Abstract

Word-network budgets distinguish the cost of loading a tape from the cost of running it.

**Theorem 1.1 (First halt and peak tape size).**

Lean statement: `D5/S0/Computability/WordNetwork/ResourceBounds.halt_cost`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/ResourceBounds.halt_cost` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each continuing tick scans and writes one tape cell. The halt scans without writing. If the run stops after w writes, the first sufficient budget is w + 1. The explicit two-sided tape never shrinks, so the terminal size is the exact peak. It is at most the starting size plus w, with one extra cell allowed when the initially empty tape takes a continuing step.

**Theorem 1.2 (Least sufficient budget at a fixed input length).**

Lean statement: `D5/S0/Computability/WordNetwork/ResourceBounds.length_fuel_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/ResourceBounds.length_fuel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Enumerate the bit strings of the given length and keep those admitted by the domain predicate. If every loaded configuration returns, incremental search finds the least budget that reaches a halt for them all. An empty domain costs zero ticks. Faults and exhaustion never count as halts. This search requires totality on the declared length class.

**Theorem 1.3 (Cells occupied by the left-hand production table).**

Lean statement: `D5/S0/Computability/WordNetwork/ResourceBounds.load_program_cells`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/ResourceBounds.load_program_cells` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For q letters and h tags the loader lays out q times (h - 1) mixed rules. Each rule's tag prefix alone occupies at least 12q cells. The product is a lower bound on the initial left tape. The two copies of the A rules, separators, optional spacers, and input data add their own cells.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/ResourceBounds.halt_cost`
- Truth anchor: `D5/S0/Computability/WordNetwork/ResourceBounds.length_fuel_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/ResourceBounds.load_program_cells`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
