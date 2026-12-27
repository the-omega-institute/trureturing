# Finite control quotients

## Abstract

Checked finite control quotients preserve the complete tape observation at every fuel.

**Definition 1.1 (Check the control rows).**

Lean statement: `D5/S0/Computability/BinaryMachine/ControlQuotient.certify`

*Formalization.* `D5/S0/Computability/BinaryMachine/ControlQuotient.certify` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The start state must be live and map to class zero. For each live state and each of the four scanned symbols, a move must have a live successor. After mapping successors to classes, the instruction must match the instruction from the chosen row source for the state's class. A row source may lie outside the live domain, and a class index may have no live preimage.

**Theorem 1.2 (Exact execution from every live state).**

Lean statement: `D5/S0/Computability/BinaryMachine/ControlQuotient.run_eq`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/BinaryMachine/ControlQuotient.run_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a quotient table, start the original machine in a live state and the quotient in its class, with the same tape. At every fuel the runs exhaust fuel together or halt with the same decision and full tape. Each move preserves the written symbol and head movement and leaves the original successor live.

## References

- Truth anchor: `D5/S0/Computability/BinaryMachine/ControlQuotient.certify`
- Truth anchor: `D5/S0/Computability/BinaryMachine/ControlQuotient.run_eq`
- Dependency: [D5/S0/Computability/BinaryMachine/Machine](Machine.md)
