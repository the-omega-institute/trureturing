# Finding the first contraction

## Abstract

A finite descent consumes postfix decisions and prepares the selected SK rewrite.

The descent starts with the five registers produced by the postfix traversal. Two transfers restore the reverse packet stream to register zero. A false top flag ends the search with that stream intact and the auxiliary registers empty.

A root decision leaves the application packet in place and retains just the K or S bit in register three. Descent into the argument puts the application packet on the reversed prefix. Descent into the function also skips the entire argument. Each skipped application consumes both of its stored decision bits.

**Theorem 1.1 (A finite threshold and the exact rewrite entry).**

Lean statement: `D5/S0/Rewriting/TypedSKLocate.locate_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKLocate.locate_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every structurally matched input has a positive fuel threshold. Below it the machine returns no result. At and above it the normal branch returns the full reverse packet stream. The other branch returns precisely the registers of the selected root rewrite. The chosen contraction has priority over both children, and the function takes priority over the argument. The original stream and the selected successor retain the surrounding bits.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKLocate.locate_run`
- Dependency: [D5/S0/Rewriting/TypedSKPostfixLabels](TypedSKPostfixLabels.md)
