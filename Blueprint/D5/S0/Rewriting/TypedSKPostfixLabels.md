# Recording the choices for a leftmost outermost search

## Abstract

A postfix stack traversal records reducibility and application choices while reversing packets.

The input stack holds only postfix bits. The controller reads each packet, preserving its contents while reversing packet order. Type and context packets leave the term labels alone. Each variable, K or S packet starts a new label.

A label has a reducibility bit followed by a unary code. The six codes distinguish a neutral head, bare K, bare S, S with one argument, K with one argument and S with two. At an application the argument label is above the function label. The controller combines the flags and gives a saturated function head precedence over both child flags.

The two decision bits distinguish a K or S contraction from descent into the function or argument. The function takes priority when both children can reduce. A false top flag stops the search before any decision is followed.

**Theorem 1.1 (Exact execution on structural postfix inputs).**

Lean statement: `D5/S0/Rewriting/TypedSKPostfixLabels.traversal_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKPostfixLabels.traversal_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every fuel below the stated threshold the machine has no result. At the threshold and above it returns the reversed packets, final label and decision stream in registers one, two and three. Registers zero and four are empty. The final reducibility bit is true exactly when the input term admits a step. This includes open terms and arbitrarily long unary payloads.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKPostfixLabels.traversal_run`
- Dependency: [D5/S0/Rewriting/TypedSK](TypedSK.md)
- Dependency: [D5/S0/Rewriting/TypedSKRootRewrite](TypedSKRootRewrite.md)
