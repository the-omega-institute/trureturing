# Frame comparison and unary readers

## Abstract

The finite framing primitives preserve complete internal type words and unary payloads.

**Theorem 1.1 (Compare matching framed type payloads).**

Lean statement: `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_agree`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_agree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The comparison instructions read two escaped payloads on separate stacks. With equal payloads they halt positively after four instructions per bit and three final instructions. Both remaining stack suffixes stay intact.

**Theorem 1.2 (Reject either kind of frame mismatch).**

Lean statement: `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same instruction bound suffices when a frame ends prematurely relative to the other frame or when two corresponding bits differ.

**Theorem 1.3 (Compare complete types).**

Lean statement: `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_type_eq`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_type_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An atom name occupies a unary block and the two children of an arrow are unambiguously delimited by their own encodings. The register-level comparison therefore decides structural equality on complete encoded types.

**Theorem 1.4 (Read an atomic type name).**

Lean statement: `D5/S0/Rewriting/TypedSKStackFrames.readUnary_atom`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackFrames.readUnary_atom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reader consumes the unary payload and its final zero, adds the original atom's internal type prefix to the stack and leaves its input suffix unchanged. The execution uses twice the name plus four instructions.

**Theorem 1.5 (Read a unary variable index).**

Lean statement: `D5/S0/Rewriting/TypedSKStackFrames.readUnary_variable`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackFrames.readUnary_variable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reader transfers a unary variable index, including its terminating zero, onto the stack without altering either remaining suffix. It runs for twice the index plus three instructions.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_agree`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_exact`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackFrames.frameComparison_type_eq`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackFrames.readUnary_atom`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackFrames.readUnary_variable`
- Dependency: [D5/S0/Computability/BinaryMachine/StackProgram](../Computability/BinaryMachine/StackProgram.md)
- Dependency: [D5/S0/Rewriting/TypedSK](TypedSK.md)
