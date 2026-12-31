# Exact repeated runs for the bi-tag tape

## Abstract

A finite tape stored in nonempty repeated runs has the same complete execution.

A run records one word and the number of repetitions after its first cell. An explicit run of blank cells retains its length. An empty side has no first cell and supplies blank only when the machine reads beyond the represented tape.

**Theorem 1.1 (Expanding one transition).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_tick`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The current state and nearest scanned word select the original instruction. A write or move changes the heads of the two lists. Expanding the resulting runs gives the exact successor, complete halted tape, or fault from the original transition.

**Theorem 1.2 (Agreement at every finite fuel budget).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_run`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction on fuel preserves both complete sides, with the same first halt decision, fault, or exhaustion for any program and initial tape.

**Theorem 1.3 (Recovering the original initial configuration).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_load`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The one-letter and two-letter production layouts and the data frames are built directly as repeated runs. Reversing the order of runs reverses the left list exactly because every run consists of equal cells. Expansion preserves every separator, explicit blank, state, and tape cell of the original loader.

The representation avoids expanding a long run while advancing its head. Constructing this initial tape enumerates the finite production blocks as runs. The number of runs and the number of represented cells measure different costs.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_load`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_run`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCompressedTape.expand_tick`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)
