# Terminal-tag execution

## Abstract

The terminal tag reaches a true halt with the complete right tape.

**Theorem 1.1 (Halt with a terminal tag at a later synchronization point).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhaseTerminal.synchronized_terminal_halts`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhaseTerminal.synchronized_terminal_halts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are at least two tags. With the terminal tag at the head, the input's letter lies in the suffix and witnesses a positive alphabet size. The terminal indexing passes consume the zeros that span the production dividers. The rightward print pass reaches an explicit or implicit blank, then the return restores the data and halts on the left sentinel in state six. The two separators precede a positive marker whose length includes the current spacer. Agreement at every tape offset preserves the true halt on the actual tape, with every suffix letter in order, three final zeros and optional exterior blanks.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhaseTerminal.synchronized_terminal_halts`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint](BiTagPhaseIndexPrint.md)
