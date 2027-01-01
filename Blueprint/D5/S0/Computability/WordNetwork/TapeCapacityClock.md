# A finite budget for a tape-cell limit

## Abstract

A four-symbol machine can be assessed within an explicit tape-cell limit.

**Theorem 1.1 (First overrun, original halt, or continued execution).**

Lean statement: `D5/S0/Computability/WordNetwork/TapeCapacityClock.assessment_spec`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/TapeCapacityClock.assessment_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a program, a legal complete starting configuration and a limit on explicit cells. The check uses a budget that counts possible configurations within the limit. For each total length it counts all splits at the head, all four-symbol tapes and all control states. If the check reports an overrun, it gives the first continuing boundary above the limit and the exact number of cells there. This can be the starting configuration. If it reports a halt, the original run at that budget has the same decision and complete tape, and that tape fits the limit. If the check exhausts its budget, the original run exhausts every finite budget and every continuing boundary fits the limit. A fault result is impossible for a legal start.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/TapeCapacityClock.assessment_spec`
- Dependency: [D5/S0/Computability/WordNetwork/ResourceBounds](ResourceBounds.md)
