# Source steps and observations on the six-state machine

## Abstract

The six-state machine preserves continuing bi-tag steps and complete terminal observations.

**Theorem 1.1 (Execute any continuing source step).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.source_continuation`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.source_continuation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A leading letter uses its near or far row according to the actual tape representation. A leading working tag selects its actual production and applies it to the suffix. Each case reaches the given continuing source result in a positive finite number of machine moves. No fuel at or below that number can give a halt. The admitted domain has at least two tags.

**Theorem 1.2 (Decode any machine halt from synchronization).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.machine_halt_payload`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.machine_halt_payload` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A halt at an arbitrary fuel must occur after each continuing synchronized segment. At the terminal source branch determinism identifies the complete physical tape. The source produces the tag and all suffix letters and the actual tape decodes to them.

**Theorem 1.3 (Preserve and reflect the terminal payload).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.source_observation_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.source_observation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a continuing source step, consume a positive prefix on the reference machine. Any reference halt must occur after this prefix, so its remaining fuel is smaller. At the source halt, the fixed decoder reads the terminal tag and all suffix letters. Any larger fuel preserves the same complete halting tape.

**Theorem 1.4 (Observe the same payload after word loading).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.encoded_load_observation_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.encoded_load_observation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original admitted loader supplies the synchronized configuration. The compiled word network preserves both the true decision and the decoded payload at the exact fuel of the reference run.

**Theorem 1.5 (Every returned word tape decodes).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.encoded_halt_payload`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.encoded_halt_payload` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every halt of the actual compiled loader comes from an original machine halt at the same fuel. Decoding the complete word tape yields the source terminal observation.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.encoded_halt_payload`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.encoded_load_observation_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.machine_halt_payload`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.source_continuation`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagMacroSimulation.source_observation_iff`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagClockwise](BiTagClockwise.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhaseTerminal](BiTagPhaseTerminal.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagPhases](BiTagPhases.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagSource](BiTagSource.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagTerminalReadout](BiTagTerminalReadout.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagTerminalSuffix](BiTagTerminalSuffix.md)
- Dependency: [D5/S0/Computability/WordNetwork/TerminalOnlyObstruction](TerminalOnlyObstruction.md)
