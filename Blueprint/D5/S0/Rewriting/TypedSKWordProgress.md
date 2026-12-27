# Word-level synchronization for a selected reduction

## Abstract

The actual typed SK word program reaches the next synchronized frame by positive local steps.

**Theorem 1.1 (A complete source round takes positive word ticks).**

Lean statement: `D5/S0/Rewriting/TypedSKWordProgress.word_progress`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKWordProgress.word_progress` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The loader uses the original context and term bytes. At a synchronization point the head is at the home position with the source frame on stack zero and the auxiliary registers empty. Explicit outer blank cells may remain.

The scan, location, contraction and restoration follow the actual stack table. Each stack instruction advances the single tape by a finite positive sequence of local moves. At each move the checked control quotient preserves the instruction and continues on the same represented tape.

The resulting path gives every selected source step an actual successor configuration of the fixed word machine. Each tick on the path is successful. The terminal observation and normalization statement are supplied separately by the shared loop's terminal theorem.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKWordProgress.word_progress`
- Dependency: [D5/S0/Rewriting/TypedSKSharedPass](TypedSKSharedPass.md)
