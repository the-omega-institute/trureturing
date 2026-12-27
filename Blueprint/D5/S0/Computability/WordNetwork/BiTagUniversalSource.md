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

**Theorem 1.3 (A query preserves the source partial result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.exact_query`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalSource.exact_query` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every submitted numerical program and natural-number argument, decoding the query code and evaluating it at zero gives the same partial result as evaluating the submitted program at that argument.

**Theorem 1.4 (The native tape preserves every numerical query).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.native_observation`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalSource.native_observation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every list code satisfying the universal evaluation law and every natural query number, the partial native evaluation projected to the main track equals the reversed, terminated binary encoding of the decoded numerical program evaluated at zero. Definedness agrees on the whole domain.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.decode_output`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.exact_query`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.fixed_single_tape`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalSource.native_observation`
