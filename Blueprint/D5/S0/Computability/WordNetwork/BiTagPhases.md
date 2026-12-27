# Counted phases of the six-state bi-tag machine

## Abstract

Count marked-symbol indexing and parity-based restoration for the literal six-state bi-tag table.

**Theorem 1.1 (Use continuing moves as a run prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhases.run_after_moves`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhases.run_after_moves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After the counted continuing moves, the remaining fuel yields the later observation.

**Theorem 1.2 (Initialize the synchronized layout).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhases.load_synchronized`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhases.load_synchronized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original loader starts with the fixed production text and the chosen even spacer. All initially loaded letters have the ordinary block encoding.

**Theorem 1.3 (Take the source production at a leading nonterminal tag).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhases.nonterminal_tag_step`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhases.nonterminal_tag_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each indexing pass consumes one zero and marks one production divider. The return restores the intervening cells, including previously used dividers. The combined tag and letter run selects the actual table row. The printing branches append zero pairs or a separator and a zero, and preserve the earlier data on return. The second letter of a two-letter row uses an extended block shorter than the terminal marker. A terminal output tag uses a separated field. Other output tags use an unbroken run. The complete path restores synchronization after a positive number of moves and excludes an earlier halt.

**Theorem 1.4 (Rotate the first letter of any admitted synchronized prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhases.synchronized_rotation`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhases.synchronized_rotation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordinary encoding selects a row in the near letter section. The extended encoding crosses the nonempty action section to select the corresponding far row. Both rows write the same ordinary letter at the right edge. The even runs restore the production text, and the odd run brings the head back to the data boundary with the new even spacer.

**Theorem 1.5 (Halt with a terminal tag at a later synchronization point).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhases.synchronized_terminal_halts`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhases.synchronized_terminal_halts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal indexing passes consume the zeros that span the production dividers. The rightward print pass reaches an explicit or implicit blank, then the return restores the data and halts on the left sentinel in state six. The two separators precede a positive marker whose length includes the current spacer. Agreement at every tape offset preserves the true halt on the actual tape, with every suffix letter in order, three final zeros and optional exterior blanks.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhases.load_synchronized`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhases.nonterminal_tag_step`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhases.run_after_moves`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhases.synchronized_rotation`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhases.synchronized_terminal_halts`
- Dependency: [D5/S0/Computability/BinaryMachine/TapeEquiv](../BinaryMachine/TapeEquiv.md)
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
