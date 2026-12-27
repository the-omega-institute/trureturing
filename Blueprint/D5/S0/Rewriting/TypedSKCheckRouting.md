# Routing the finite checker

## Abstract

The finite checker dispatches complete token packets through the assembled control graph.

**Theorem 1.1 (One routed step).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.routed_next`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.routed_next` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An operation with the prescribed address mapping preserves the successor label and every register.

**Theorem 1.2 (A routed block).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.routed_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.routed_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete local execution reaches the specified return label with its exact step count and registers.

**Theorem 1.3 (Join continuing executions).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.link`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.link` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consecutive continuing executions concatenate at their shared label and register frame, with additive step count.

**Theorem 1.4 (Dispatch a complete header).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.header_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.header_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three bits select the next phase and leave the remaining input and both data stacks unchanged.

**Theorem 1.5 (Dispatch at end of input).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.header_at_end`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.header_at_end` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An empty input at the header phase reaches the result phase in one step without changing the registers.

**Theorem 1.6 (Append token streams).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.packet_append`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.packet_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encoding a concatenation of packets is the composition of the two encodings on the same suffix.

**Theorem 1.7 (Read a type).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.type_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.type_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checker reads one complete postfix-encoded type and pushes the internal prefix form within the exact type-read bound.

**Theorem 1.8 (Read the assumptions).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.context_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.context_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checker reads the context prefix, leaves the input suffix available and loads the complete context encoding.

**Theorem 1.9 (Read an in-range variable).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.variable_hit`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.variable_hit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A valid unary index retrieves the selected type and preserves the whole context, within the stated step bound.

**Theorem 1.10 (Reject an out-of-range variable).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.variable_miss`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.variable_miss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An index beyond the context reaches rejection within the stated step bound.

**Theorem 1.11 (Check an application).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckRouting.application_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckRouting.application_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An atomic function or incompatible argument reaches rejection. A compatible arrow leaves its codomain on the stack.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.application_walk`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.context_walk`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.header_at_end`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.header_walk`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.link`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.packet_append`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.routed_next`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.routed_walk`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.type_walk`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.variable_hit`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckRouting.variable_miss`
- Dependency: [D5/S0/Rewriting/TypedSKSyntaxInput](TypedSKSyntaxInput.md)
