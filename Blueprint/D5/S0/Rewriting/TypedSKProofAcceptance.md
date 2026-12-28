# Proof acceptance from two executions on one annotated input

## Abstract

Replay two physical observations on one annotated SK input and verify its declared type.

The evidence provides a fuel bound for each program and a claimed normal form. Replay starts both machines on the same context and original annotated term. A fixed loader either places the bits under the head or puts them in the first stack register with literal boundaries. Compare the entire result frame and the entire claimed normal form frame. Distinguish exhaustion, faults and negative halts.

**Theorem 1.1 (What a successful replay reads).**

Lean statement: `D5/S0/Rewriting/TypedSKProofAcceptance.replay_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofAcceptance.replay_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Acceptance requires both complete comparisons at the given budgets. The first program returns the accepted type code and the second returns the claimed normal term encoded with the original context. Together these reads suffice.

**Theorem 1.2 (The accepted claim is unique).**

Lean statement: `D5/S0/Rewriting/TypedSKProofAcceptance.replay_conclusions_unique`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofAcceptance.replay_conclusions_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At fixed input, increasing either budget preserves its successful output bits. Decoding those complete type and term frames shows that any two accepted claims agree on the asserted type and on the normal form.

**Theorem 1.3 (Acceptance preserves the declared type).**

Lean statement: `D5/S0/Rewriting/TypedSKProofAcceptance.accept_sound`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofAcceptance.accept_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the actual checking and evaluation contracts, a positive replay gives the declared type to the input and the selected normal form. Preservation along the extracted source path gives the final typing judgment.

**Theorem 1.4 (Completeness for a given term).**

Lean statement: `D5/S0/Rewriting/TypedSKProofAcceptance.accepted_iff_type`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofAcceptance.accepted_iff_type` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a typed term, source normalization supplies a finite path. The two execution contracts then supply finite target budgets and the same normal form frame. Actual verifier acceptance conversely gives the typing judgment.

**Theorem 1.5 (Existence of an accepted derivation).**

Lean statement: `D5/S0/Rewriting/TypedSKProofAcceptance.derives_iff_acceptance`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofAcceptance.derives_iff_acceptance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under both execution contracts, quantify over annotated terms and apply the Hilbert equivalence. The verifier replays a supplied term and supplied evidence.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKProofAcceptance.accept_sound`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofAcceptance.accepted_iff_type`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofAcceptance.derives_iff_acceptance`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofAcceptance.replay_conclusions_unique`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofAcceptance.replay_iff`
- Dependency: [D5/S0/Computability/BinaryMachine/StackEncoding](../Computability/BinaryMachine/StackEncoding.md)
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](../Computability/WordNetwork/Simulation.md)
- Dependency: [D5/S0/Rewriting/TypedSKCodec](TypedSKCodec.md)
- Dependency: [D5/S0/Rewriting/TypedSKNormalization](TypedSKNormalization.md)
