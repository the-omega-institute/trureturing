# The finite annotated SK checker

## Abstract

A fixed stack controller reads the annotated SK bit stream and emits the original result code.

**Theorem 1.1 (Counting the actual instruction tables).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckMachine.checker_ordinary_size`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckMachine.checker_ordinary_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The assembled stack graph has 315 labels. The ordinary single-tape compiler allocates 18,605 states, including initialization.

**Theorem 1.2 (Malformed bits give the original malformed code).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckMachine.checker_malformed`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckMachine.checker_malformed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Syntax preflight preserves the bits and checks the full frame before typing. An invalid input stops with decision false and the two-bit malformed code.

**Theorem 1.3 (Every input gives the canonical typed SK result).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckMachine.checker_total`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckMachine.checker_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Valid syntax is consumed in postfix order. The context and original annotations determine the output. The same instruction table terminates on every raw input with a quadratic stack-instruction bound in the input length.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKCheckMachine.checker_malformed`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckMachine.checker_ordinary_size`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckMachine.checker_total`
- Dependency: [D5/S0/Rewriting/TypedSKCheckAnnotations](TypedSKCheckAnnotations.md)
