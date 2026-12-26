# Local updates on a growing word tape

## Abstract

A growing word tape can update its head locally and stays finite after each finite prefix.

**Theorem 1.1 (Two-word instruction encoding).**

Lean statement: `D5/S0/Computability/WordNetwork/Tape.ofWords_toWords`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Tape.ofWords_toWords` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One word gives the next state, or zero at a halt. The other word encodes one of twelve write/move choices or a halting decision. Decoding reverses this encoding when the control state count fits in the state word.

**Theorem 1.2 (Reading a serialized table).**

Lean statement: `D5/S0/Computability/WordNetwork/Tape.wordTable_read`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Tape.wordTable_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Decoding the two words at a given state and scanned-symbol index retrieves the instruction used by the logical table. Four entries per state and two words per entry give eight words per state in this encoding.

**Theorem 1.3 (Finite input).**

Lean statement: `D5/S0/Computability/WordNetwork/Tape.initial_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Tape.initial_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The input loader produces a valid configuration for the program. The initial state is in range, every represented cell uses a valid symbol, and the tape contains exactly one word per input bit. Unrepresented cells are blank.

**Theorem 1.4 (One local update).**

Lean statement: `D5/S0/Computability/WordNetwork/Tape.tick_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Tape.tick_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A valid configuration either halts with the same tape or produces a valid successor. A successful transition never reduces the represented word count. It adds at most one word from a nonempty tape, or two words from the empty tape. A tick from a valid configuration cannot fault. If a malformed word lies away from the head, a tick can move over valid data without detecting it. It faults when that word is scanned.

**Theorem 1.5 (Finite execution prefixes).**

Lean statement: `D5/S0/Computability/WordNetwork/Tape.advances_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/Tape.advances_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After n successful transitions from a valid configuration, the result is valid. Its tape has at most the initial word count plus n, with an additional word allowed if the tape starts empty and n is positive.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/Tape.advances_valid`
- Truth anchor: `D5/S0/Computability/WordNetwork/Tape.initial_valid`
- Truth anchor: `D5/S0/Computability/WordNetwork/Tape.ofWords_toWords`
- Truth anchor: `D5/S0/Computability/WordNetwork/Tape.tick_valid`
- Truth anchor: `D5/S0/Computability/WordNetwork/Tape.wordTable_read`
