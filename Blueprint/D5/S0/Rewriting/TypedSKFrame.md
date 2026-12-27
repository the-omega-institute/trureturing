# From the original packet stream to the selected contraction

## Abstract

The actual SK packet stream selects the leftmost outermost step and restores the original codec.

Each packet is obtained by running the codec's token writer with an empty tail. The concatenation is exactly the original input. Reversing the packet order puts the term before the context and places the argument before the function of each application.

The locator gives a root contraction priority over its children. When both children can reduce, it selects the function. An open head can still lead to a step in an argument.

**Theorem 1.1 (The three finite interfaces on every context and term).**

Lean statement: `D5/S0/Rewriting/TypedSKFrame.frame_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKFrame.frame_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the scan threshold the registers are exactly the locator input. The locator has a positive threshold. If the strategy finds no successor, the reversed stream is intact. Otherwise the registers are precisely the root controller entry, and the contracted stream is the reverse packet order of the selected successor in the same context. The packet reversal controller restores the forward codec at its exact threshold. Below each respective threshold the observation is empty.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKFrame.frame_run`
- Dependency: [D5/S0/Rewriting/TypedSKCodec](TypedSKCodec.md)
- Dependency: [D5/S0/Rewriting/TypedSKLocate](TypedSKLocate.md)
- Dependency: [D5/S0/Rewriting/TypedSKNormalization](TypedSKNormalization.md)
- Dependency: [D5/S0/Rewriting/TypedSKTokenTurn](TypedSKTokenTurn.md)
