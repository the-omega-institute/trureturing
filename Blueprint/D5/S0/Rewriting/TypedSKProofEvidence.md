# Proof extraction from the finite search

## Abstract

A successful finite search computes a typed term and two replay budgets.

Read the marked states from older rounds to newer rounds. For a hypothesis, take the first position carrying its type. For elimination, apply the term for the implication to the term for its antecedent. For introduction, locate each premise variable in the extended context by type, then remove the first slot by typed abstraction.

**Theorem 1.1 (The reconstructed term has the goal type).**

Lean statement: `D5/S0/Rewriting/TypedSKProofEvidence.extractTerm_typed`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofEvidence.extractTerm_typed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Prefer a direct function when the body applies it to the dropped variable, or use K when the body uses no dropped variable. Confirm the derived type before choosing that term. The recursive fallback uses the typed identity for the first slot, K for the remaining leaves, and typed S for applications. At the root, variable positions are interpreted in the original assumption list.

**Theorem 1.2 (A term is extracted exactly on success).**

Lean statement: `D5/S0/Rewriting/TypedSKProofEvidence.extractTerm_iff_search`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofEvidence.extractTerm_iff_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rules recorded in a fresh round refer to prior marks. The table of terms therefore contains all the premises when it reconstructs a state. The resulting term is checked in the original ordered context.

**Theorem 1.3 (The extracted submission is accepted).**

Lean statement: `D5/S0/Rewriting/TypedSKProofEvidence.extract_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofEvidence.extract_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both original programs run on the same input frame from their own loaders. Each budget includes its first stopping step. The checker must return the full code of the goal type, and the normalizer's frame must recover the original context and the normal term. Shortening either budget gives fuel exhaustion for that program.

**Theorem 1.4 (Evidence is extracted exactly on success).**

Lean statement: `D5/S0/Rewriting/TypedSKProofEvidence.extract_iff_search`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofEvidence.extract_iff_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The search and its reconstruction use finite subformula states. For a typed reconstruction, termination of the two original programs enables the separate executions that produce replay budgets and a normal term.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKProofEvidence.extractTerm_iff_search`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofEvidence.extractTerm_typed`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofEvidence.extract_iff_search`
- Truth anchor: `D5/S0/Rewriting/TypedSKProofEvidence.extract_valid`
- Dependency: [D5/S0/Rewriting/TypedSKExecutableAcceptance](TypedSKExecutableAcceptance.md)
- Dependency: [D5/S0/Rewriting/TypedSKProofSearch](TypedSKProofSearch.md)
