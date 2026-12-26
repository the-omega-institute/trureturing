# A fixed universal source on a single tape

## Abstract

A fixed partial recursive interpreter has a single-tape realization with exact output.

**Theorem 1.1 (The universal source preserves partial results).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.fixed_single_tape`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalSource.fixed_single_tape` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encode the source code composed with its constant argument. The fixed interpreter reads that code number as input. The stack machine, one-tape simulation, and Post-Turing machine have the same halting domain. On halt the main track contains the reversed, terminated binary encoding of the actual result. One finite set of control labels contains the start and is closed under all local transitions.

**Theorem 1.2 (Reading the terminal main track).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.decode_output`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalSource.decode_output` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Project the main component of each cell, including the marked bottom cell. Read through the first absent component, reverse the result, and decode the binary digits followed by the terminator. Zero has only the terminator. One has a one digit and the terminator.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.decode_output`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.fixed_single_tape`
- Dependency: [D5/S3/ObserverMemory/Prediction/ActualFirstTerminationMemory](../../../S3/ObserverMemory/Prediction/ActualFirstTerminationMemory.md)
