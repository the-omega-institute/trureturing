# Type stacks, context frames and result encoding

## Abstract

The storage operations split and select complete types, maintain the context, and write a canonical result.

**Theorem 1.1 (Atomic type packet).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.unary_atom_packet`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.unary_atom_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original atom packet contains the three header bits, the unary name, its terminal zero and the supplied suffix.

**Theorem 1.2 (Variable packet).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.unary_variable_packet`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.unary_variable_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The variable header is followed by the same unary payload and suffix as an atom. Framing and type checking use this packet equality.

**Theorem 1.3 (Serialize a sequence of tokens).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.putTokens_eq_foldr`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.putTokens_eq_foldr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Folding the original token encoder from the empty suffix gives the complete original bit sequence.

**Theorem 1.4 (Split a concatenation of internal types).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.typeSegment_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.typeSegment_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The machine starts with one pending subtree. An arrow replaces the current subtree with two, and an atom reads its unary name through the terminating zero. The first complete type is reversed onto the destination. The input suffix and the earlier contents of the destination are preserved.

**Theorem 1.5 (Select a context frame by unary index).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.frameIndex_hit`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.frameIndex_hit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each pending index bit moves one complete frame to the saved register. The selected frame is then moved to a separate register. Reverse order records the exact bits for both moves and leaves all subsequent input intact.

**Theorem 1.6 (Reject an index beyond the last frame).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.frameIndex_miss`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.frameIndex_miss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After all available frames have been moved, attempting to read another frame returns a negative halt, both at the boundary and with unused index bits.

**Theorem 1.7 (Split a type with pending input).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.delimitedTypeSegment_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.delimitedTypeSegment_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A delimiter separates the pending word from the markers used during traversal. The complete type is reversed onto the destination in two plus its prefix cost plus one instructions. The original suffix, saved word and pending markers are preserved.

**Theorem 1.8 (Write the original accepted type code).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.typeResult_exec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.typeResult_exec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting from the complete internal type prefix, the program writes the codec's accepted result on the source register. The two other registers are empty at both endpoints.

**Theorem 1.9 (Add a typed context entry).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.contextBind_exec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.contextBind_exec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binder moves the complete internal type to the beginning of the context representation, clearing the source and scratch registers. The bound is five times the type prefix length plus five instructions.

**Theorem 1.10 (Find a type by its context index).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.contextVariable_hit`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.contextVariable_hit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of unary index bits equals the number of preceding entries. The finite execution returns the exact selected type on the stack, preserves the complete original context and clears both scratch registers.

**Theorem 1.11 (Reject an unbound context index).**

Lean statement: `D5/S0/Rewriting/TypedSKStackStorage.contextVariable_miss`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackStorage.contextVariable_miss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An index with at least as many unary bits as there are context entries cannot select a type. The bound depends only on the length of the context representation and gives a negative execution.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.contextBind_exec`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.contextVariable_hit`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.contextVariable_miss`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.delimitedTypeSegment_run`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.frameIndex_hit`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.frameIndex_miss`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.putTokens_eq_foldr`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.typeResult_exec`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.typeSegment_run`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.unary_atom_packet`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackStorage.unary_variable_packet`
- Dependency: [D5/S0/Computability/BinaryMachine/StackWords](../Computability/BinaryMachine/StackWords.md)
- Dependency: [D5/S0/Rewriting/TypedSKCodec](TypedSKCodec.md)
- Dependency: [D5/S0/Rewriting/TypedSKStackFrames](TypedSKStackFrames.md)
