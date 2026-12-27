# One round and the final readout

## Abstract

The shared SK loop executes the selected step and returns the exact normal form in the original codec.

The shared machine takes the original context and term stream on register zero. The label scan and locator transfer control at their successful exits. The normal exit has a separate path through the two transfers and the clearing of the auxiliary registers.

After a contraction the packet controller restores forward order. Its return bit selects the next scan. On the normal branch the same restoration ends in a successful halt.

**Theorem 1.1 (Exact fuel composition and normalization).**

Lean statement: `D5/S0/Rewriting/TypedSKSharedPass.pass_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSharedPass.pass_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every context and term, a selected successor has a positive instruction count. The actual stack controller returns to its entry state with the exact successor frame in that many steps. Subtracting that count from any fuel gives the remaining observation on that frame. A normal term has a positive threshold for returning its original encoding. For each well-typed term the strategy reaches a normal form of the same type. The machine returns its full context and term encoding on register zero with the other registers empty, and gives no result at smaller fuel.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKSharedPass.pass_run`
- Dependency: [D5/S0/Rewriting/TypedSKFrame](TypedSKFrame.md)
- Dependency: [D5/S0/Rewriting/TypedSKSharedRoot](TypedSKSharedRoot.md)
