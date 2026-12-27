# The 4,008-state typed SK word checker

## Abstract

The annotated SK checker has an exact single-tape control quotient of 4008 states.

**Theorem 1.1 (The packed table starts at state zero).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckNetwork.compact_start`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckNetwork.compact_start` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordinary initial control state projects to the first state of the compact table.

**Theorem 1.2 (Compaction preserves the complete observation).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckNetwork.network_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckNetwork.network_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every four-symbol edge out of a retained state preserves its write, movement, halt bit and successor class. This gives the original complete tape at the same budget.

**Theorem 1.3 (An actual stack run gives a word-tape halt).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckNetwork.stack_to_network`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckNetwork.stack_to_network` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source stack execution supplies its own successful or rejecting halt. Its original compiler provides the tape budget, and the compact table preserves that execution.

**Theorem 1.4 (Malformed codes reach an ordinary rejection).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckNetwork.network_malformed`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckNetwork.network_malformed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The whole input is checked before typing. A malformed stream emits the designated code at a budget computed from a linear stack bound.

**Theorem 1.5 (A finite physical budget for every raw input).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckNetwork.checker_network_total`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckNetwork.checker_network_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual compact table terminates with the canonical decision and result code. The stated stack bound yields a physical budget in the input length, and the terminal tape length is bounded by the input length plus twice the physical fuel.

**Theorem 1.6 (Every observed halt carries the same result).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckNetwork.checker_network_observation`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckNetwork.checker_network_observation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any budget, a halting observation agrees with the annotated checker for both its decision and its payload. The comparison uses a complete decoded tape.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKCheckNetwork.checker_network_observation`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckNetwork.checker_network_total`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckNetwork.compact_start`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckNetwork.network_malformed`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckNetwork.network_run`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckNetwork.stack_to_network`
- Dependency: [D5/S0/Computability/BinaryMachine/ControlQuotient](../Computability/BinaryMachine/ControlQuotient.md)
- Dependency: [D5/S0/Rewriting/TypedSKCheckMachine](TypedSKCheckMachine.md)
