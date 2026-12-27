# Reading the normal form from the physical tape

## Abstract

The shared SK word network returns the original context and the unique selected normal form.

The input has the codec's context and term bits in register zero and four empty auxiliary registers. The target starts on that encoded home tape. A sufficient physical budget follows from the stack instruction count and the simulation bound.

An earlier successful observation persists with more fuel. This makes it possible to isolate the first physical halt within the sufficient budget. The output is read from the final head through the first non-bit symbol.

**Theorem 1.1 (A complete observation for every well-typed input).**

Lean statement: `D5/S0/Rewriting/TypedSKTerminal.terminal_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKTerminal.terminal_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Below the first halt the network reports fuel exhaustion. At and above it the network returns the same successful observation including the complete tape. The bit prefix decodes to the original context and a normal term of the original type. Any terminating sequence of selected steps ending in a normal term has that same result.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKTerminal.terminal_run`
- Dependency: [D5/S0/Rewriting/TypedSKSharedPass](TypedSKSharedPass.md)
