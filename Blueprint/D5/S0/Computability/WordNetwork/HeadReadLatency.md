# Time needed to read a distant input cell

## Abstract

A distant input cell cannot affect an earlier single-head termination decision.

**Theorem 1.1 (Equal observations before a distant scan).**

Lean statement: `D5/S0/Computability/WordNetwork/HeadReadLatency.observation_eq`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/HeadReadLatency.observation_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare configurations of the same deterministic word-tape program and with the same control state. The left side is indexed from one and the right side from zero at the head. Every cell strictly nearer than the tick budget has the same symbol on both tapes, with unrepresented cells read as blank. Each tick scans before writing and moving by at most one cell. The shared neighborhood can shrink by at most one cell per step. The two bounded observations agree on exhaustion, the fault label or the halting decision. This port exposes no terminal tape cells.

**Theorem 1.2 (An unbounded family for the 4008-state checker).**

Lean statement: `D5/S0/Computability/WordNetwork/HeadReadLatency.checker_tail_latency`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/HeadReadLatency.checker_tail_latency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a context with an identity-shaped arrow, its atomic argument type, and a third atom with unary name n. The two inputs encode an application with opposite lookup orders. The first input is accepted and the second rejected. They each occupy n plus 43 cells and first differ at index n plus 34. Neither halts or faults within n plus 34 ticks. Each therefore needs at least input length minus eight ticks, including the decisive scan. The count starts after the ordinary bit loader and excludes any external pass over the output.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/HeadReadLatency.checker_tail_latency`
- Truth anchor: `D5/S0/Computability/WordNetwork/HeadReadLatency.observation_eq`
- Dependency: [D5/S0/Rewriting/TypedSKCheckNetwork](../../Rewriting/TypedSKCheckNetwork.md)
