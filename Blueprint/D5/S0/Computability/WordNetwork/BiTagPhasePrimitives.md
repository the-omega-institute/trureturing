# Continuing moves and initial synchronization

## Abstract

Counted moves and synchronization for the six-state bi-tag machine.

**Theorem 1.1 (Initialize the synchronized layout).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.load_synchronized`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.load_synchronized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original loader starts with the fixed production text and the chosen even spacer. All initially loaded letters have the ordinary block encoding.

**Theorem 1.2 (Join two successful continuing paths).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.afterMoves_add`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.afterMoves_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If each counted path ends at the start of the next, their sum reaches the same final configuration.

**Theorem 1.3 (Exclude a halt within a continuing prefix).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.run_none_before`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.run_none_before` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any fuel at most the length of a successful continuing prefix, the reference run returns no halt.

**Theorem 1.4 (Replay a continuing path on an equivalent tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.afterMoves_equivalent`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.afterMoves_equivalent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Agreement of the state and all tape offsets yields an equivalent endpoint after the same number of moves.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.afterMoves_add`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.afterMoves_equivalent`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.load_synchronized`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagPhasePrimitives.run_none_before`
- Dependency: [D5/S0/Computability/WordNetwork/TerminalOnlyObstruction](TerminalOnlyObstruction.md)
