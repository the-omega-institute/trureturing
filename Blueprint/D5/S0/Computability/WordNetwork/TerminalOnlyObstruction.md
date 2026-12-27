# A terminal-only bi-tag input that diverges on the reference tape

## Abstract

The current empty-production-table layout can diverge on a terminal bi-tag input.

**Definition 1.1 (Halting for the fixed terminal-only input).**

Lean statement: `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.claim`

*Formalization.* `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use one A letter and one E tag. The E tag is terminal, there are no nonterminal productions, and the dataword is the terminal tag followed by the letter. Set the spacer count to zero. The abstract bi-tag halt rule applies immediately. The claim asks whether any finite tick budget yields a halt observation of the current loaded reference machine.

**Theorem 1.2 (No tick budget yields a halt observation).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After 960 successful moves the head is beyond the original left tape. In state u1 it sees a blank and the left list is empty. Each subsequent step writes the separator, moves left, and returns to u1 on another blank. Thus no fuel budget yields a halt observation. This result concerns the current loader's empty-table convention.

**Theorem 1.3 (Use continuing moves as a run prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.run_after_moves`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.run_after_moves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After the counted continuing moves, the remaining fuel yields the later observation.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.claim`
- Truth anchor: `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.result`
- Truth anchor: `D5/S0/Computability/WordNetwork/TerminalOnlyObstruction.run_after_moves`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
