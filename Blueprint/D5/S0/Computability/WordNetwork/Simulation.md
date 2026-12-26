# Simulation of a tape machine by a growing word network

## Abstract

Encoding the four symbols and finite control of a tape machine gives an exact local simulation.

**Theorem 1.1 (Full tape readout).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.decode_encode_tape`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.decode_encode_tape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoder recovers the two head-relative lists exactly, including represented blank symbols. Reading the full tape is an observation, separate from a tick.

**Theorem 1.2 (Valid encoding).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.encode_config_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.encode_config_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any finite source configuration of a machine with at most 4096 states has a valid encoding, including one with stored data on both sides of the head.

**Theorem 1.3 (Bit-input initialization).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.initial_encode`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.initial_encode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Loading bits directly into the word network gives the encoding of the source machine on the same bits.

**Theorem 1.4 (Exact transition simulation).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.tick_encode`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.tick_encode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One source instruction takes one network tick. A continuing instruction yields the next encoded configuration. A halting instruction yields the same decision and encoded tape.

**Theorem 1.5 (Bounded execution).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.run_encode`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.run_encode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every fuel budget, both executions either return the corresponding halt observation or exhaust fuel. Network faults are unreachable from an encoded source state.

**Definition 1.6 (Six-state reference).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.biTagReference`

*Formalization.* `D5/S0/Computability/WordNetwork/Simulation.biTagReference` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The table is from Section 3.4 of Four small universal Turing machines, by Neary and Woods. The missing entry is encoded as a halt. Application to bi-tag inputs requires their initial tape encoding and a separate readout of the resulting tape.

**Theorem 1.7 (Two-sided bi-tag loader).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.load_scans_data`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.load_scans_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The production code and spacer blocks are to the left of the head. The dataword begins under the head in the starting state and the omitted cells on both sides are blank. The scanned symbol is the code for b whether the dataword starts with an A letter or an E tag.

**Theorem 1.8 (Empty bit prefix at every reference halt).**

Lean statement: `D5/S0/Computability/WordNetwork/Simulation.bi_tag_empty_output_at_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Simulation.bi_tag_empty_output_at_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every halted run has returned true at a blank scanned cell. The default bit-prefix observation is empty. For example, the final tapes with a blank followed by bit zero and a blank followed by bit one give the same bit prefix, even though the full tapes differ.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.biTagReference`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.bi_tag_empty_output_at_halt`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.decode_encode_tape`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.encode_config_valid`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.initial_encode`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.load_scans_data`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.run_encode`
- Truth anchor: `D5/S0/Computability/WordNetwork/Simulation.tick_encode`
- Dependency: [D5/S0/Computability/BinaryMachine/Machine](../BinaryMachine/Machine.md)
- Dependency: [D5/S0/Computability/WordNetwork/Tape](Tape.md)
