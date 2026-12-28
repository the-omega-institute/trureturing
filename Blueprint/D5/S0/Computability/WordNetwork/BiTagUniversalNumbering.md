# Numbering the native interpreter

## Abstract

Executable numbering for the four-track alphabet and a supplied closed list of source labels.

Each native cell contains a bottom marker and four optional track symbols. Each optional symbol has five possibilities. Thus two times five to the fourth gives 1250 codes. A supplied closed list of native labels gives the finite control numbering. Repeated labels use their first index.

**Theorem 1.1 (The blank has code zero).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.alphabet_blank`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.alphabet_blank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The alphabet equivalence sends the native blank to zero in the finite alphabet of 1250 symbols.

**Theorem 1.2 (The numbered start is the supplied start).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.starts_exactly`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.starts_exactly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a closed list of labels containing the native start, reading the list at the numbered start index returns that original label.

**Theorem 1.3 (Every numbered transition is the original transition).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.step_exactly`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.step_exactly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any position in the closed list and on any native cell, number the cell, execute the numbered transition, and read its next label from the list. The optional result equals the original transition with its tape instruction numbered. Both sides retain the undefined transition as absence.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.alphabet_blank`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.starts_exactly`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalNumbering.step_exactly`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagTM0Ring](BiTagTM0Ring.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalSource](BiTagUniversalSource.md)
