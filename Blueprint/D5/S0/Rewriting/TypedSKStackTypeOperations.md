# Finite type operations

## Abstract

The stack programs construct annotated types and implement the type check for application.

**Theorem 1.1 (Compare the argument and domain).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeApplication_arrow`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeApplication_arrow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a function type with an arrow at its head, the application program returns precisely the decision of structural equality of its domain and the argument type. On equality it returns the codomain while preserving both remaining words.

**Theorem 1.2 (Reject an atomic function type).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeApplication_atom`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeApplication_atom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An atom cannot supply the arrow required by the application instruction. The decision is negative after two instructions.

**Theorem 1.3 (Construct an arrow from two types).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeArrow_exec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeArrow_exec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite program counts the two type prefixes and reverses each before combining them into the ordered arrow encoding. The original stack suffix is preserved and the auxiliary registers are cleared.

**Theorem 1.4 (Construct the standalone K type).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeK_exec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeK_exec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the two argument types already available in separate registers, this constructor adds the type of K to the stack and preserves the two originals. The exact execution takes ten times the first prefix length, five times the second, and sixteen additional instructions.

**Theorem 1.5 (Construct the standalone S type).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeS_exec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeS_exec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This constructor reads three already available type registers and adds the type of S while preserving all three originals. Its exact execution takes fifteen times the first prefix length, ten times the combined lengths of the second and third, and forty additional instructions.

**Theorem 1.6 (Apply a function on the type stack).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeStackApply_arrow`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeStackApply_arrow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The wrapper extracts the argument and the function domain directly from one stack. The finite execution tests their structural equality. If they agree, the result contains only the codomain and original suffix, with empty auxiliary registers.

**Theorem 1.7 (Reject application of an atomic type).**

Lean statement: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeStackApply_atom`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackTypeOperations.typeStackApply_atom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the argument is followed by an atomic function type, the same stack wrapper yields a negative execution. The bound includes extracting the argument and testing the shape of the function type.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeApplication_arrow`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeApplication_atom`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeArrow_exec`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeK_exec`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeS_exec`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeStackApply_arrow`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackTypeOperations.typeStackApply_atom`
- Dependency: [D5/S0/Computability/BinaryMachine/StackFrame](../Computability/BinaryMachine/StackFrame.md)
- Dependency: [D5/S0/Rewriting/TypedSKStackStorage](TypedSKStackStorage.md)
