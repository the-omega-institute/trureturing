# Finite control quotients

## Abstract

Checked finite control quotients preserve the complete tape observation at every fuel.

**Definition 1.1 (Check the control rows).**

Lean statement: `D5/S0/Computability/BinaryMachine/ControlQuotient.certify`

*Formalization.* `D5/S0/Computability/BinaryMachine/ControlQuotient.certify` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every live state, all four possible scanned symbols must preserve the live domain and agree with the representative after mapping successors to classes. The table also certifies the start class.

**Theorem 1.2 (Exact execution from every live state).**

Lean statement: `D5/S0/Computability/BinaryMachine/ControlQuotient.run_eq`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/BinaryMachine/ControlQuotient.run_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite class count, any original machine, any live state and any input tape, both runs with the same fuel have identical observations. They have the same exhaustion behavior and return the same decision and full tape when they halt. Each step preserves the write and head movement and leaves the next original state live.

## References

- Truth anchor: `D5/S0/Computability/BinaryMachine/ControlQuotient.certify`
- Truth anchor: `D5/S0/Computability/BinaryMachine/ControlQuotient.run_eq`
- Dependency: [D5/S0/Computability/BinaryMachine/Machine](Machine.md)
