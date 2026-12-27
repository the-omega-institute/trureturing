# Nonterminal production on the six-state bi-tag machine

## Abstract

The selected nonterminal production restores synchronization.

**Theorem 1.1 (Take the source production at a leading nonterminal tag).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhases.nonterminal_tag_step`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhases.nonterminal_tag_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each indexing pass consumes one zero and marks one production divider. The return restores the intervening cells, including previously used dividers. The combined tag and letter run selects the actual table row. The printing branches append zero pairs or a separator and a zero, and preserve the earlier data on return. The second letter of a two-letter row uses an extended block shorter than the terminal marker. A terminal output tag uses a separated field. Other output tags use an unbroken run. The complete path restores synchronization after a positive number of moves and excludes an earlier halt.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhases.nonterminal_tag_step`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhaseRotation](BiTagPhaseRotation.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhaseTerminal](BiTagPhaseTerminal.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagSource](BiTagSource.md)
- Dependency: [D5/S0/Computability/WordNetwork/TerminalOnlyObstruction](TerminalOnlyObstruction.md)
