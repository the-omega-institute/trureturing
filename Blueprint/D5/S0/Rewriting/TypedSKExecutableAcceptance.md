# Proof acceptance using the two fixed word networks

## Abstract

The fixed word-network checker and normalizer verify the same annotated SK proof.

The checker reads the canonical bits under the tape head. The normalizer receives those same bits in the first register of its tape. Both replay budgets belong to the supplied evidence.

**Theorem 1.1 (Read a complete terminal tape).**

Lean statement: `D5/S0/Rewriting/TypedSKExecutableAcceptance.read_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKExecutableAcceptance.read_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a target halts at the supplied budget on its loaded input with an encoded tape, reading the same target at that budget returns the decision and the tape output. Both halves of the submitted proof use this readback.

**Theorem 1.2 (The checker reads the exact annotated type).**

Lean statement: `D5/S0/Rewriting/TypedSKExecutableAcceptance.checker_replay`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKExecutableAcceptance.checker_replay` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful read of the complete type code gives the typing judgment. Every typed input produces that read at some finite physical budget.

**Theorem 1.3 (The two terminal tapes certify the reduction).**

Lean statement: `D5/S0/Rewriting/TypedSKExecutableAcceptance.accept_sound`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKExecutableAcceptance.accept_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the submission is accepted, both networks halt at the supplied budgets on the original input. The first tape carries the declared type result. The second decodes to the original context and the claimed normal term. Both terms have the declared type. The source strategy reaches the claimed term in finitely many steps and cannot reduce it further.

**Theorem 1.4 (Completeness for the submitted annotated term).**

Lean statement: `D5/S0/Rewriting/TypedSKExecutableAcceptance.accepted_iff_type`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKExecutableAcceptance.accepted_iff_type` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the checker halt and the normalizer threshold to construct evidence for a typed input. An accepted submission supplies the converse typing judgment.

**Theorem 1.5 (Derivability and existence of a submission).**

Lean statement: `D5/S0/Rewriting/TypedSKExecutableAcceptance.derives_iff_acceptance`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKExecutableAcceptance.derives_iff_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The final statement quantifies over both a term and its evidence. The executable entry consumes those supplied values.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKExecutableAcceptance.accept_sound`
- Truth anchor: `D5/S0/Rewriting/TypedSKExecutableAcceptance.accepted_iff_type`
- Truth anchor: `D5/S0/Rewriting/TypedSKExecutableAcceptance.checker_replay`
- Truth anchor: `D5/S0/Rewriting/TypedSKExecutableAcceptance.derives_iff_acceptance`
- Truth anchor: `D5/S0/Rewriting/TypedSKExecutableAcceptance.read_halt`
- Dependency: [D5/S0/Rewriting/TypedSKCheckNetwork](TypedSKCheckNetwork.md)
- Dependency: [D5/S0/Rewriting/TypedSKProofAcceptance](TypedSKProofAcceptance.md)
- Dependency: [D5/S0/Rewriting/TypedSKTerminal](TypedSKTerminal.md)
