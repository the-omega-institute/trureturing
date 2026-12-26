# Recovering finite words from first-disagreement queries

## Abstract

Exact fixed and adaptive identification with first-disagreement queries.

**Definition 1.1 (Depth-only response).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A query is a full focus word. The response is the index of the first difference, or a separate response for an exact match. The full response additionally gives the hidden symbol at that index.

**Theorem 1.2 (Stability of a first-disagreement response).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.projection_peripheral_agreement_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.projection_peripheral_agreement_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a word first disagrees with a focus at position d, another word gives the same full response exactly when the two words agree through d inclusive. The indices after d are unrestricted.

**Theorem 1.3 (Whole-word recovery with full responses).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.full_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.full_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive length K and at least two alphabet symbols, a fixed family identifies every hidden word exactly when it contains a focus extending every length-(K−1) prefix.

If a prefix is missing, two distinct words extending it give the same response at every focus. If the prefix is covered, the corresponding focus gives either a match or the last symbol, and its response also fixes the prefix.

**Theorem 1.4 (Whole-word recovery with depths alone).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive length, a fixed family identifies every word from depths alone exactly when it omits at most one word per length-(K−1) prefix. A queried word is identified by its match response. Two missing words with the same prefix are indistinguishable. With different prefixes, a focus extending one prefix separates them. The criterion includes single-symbol alphabets.

**Theorem 1.5 (Minimum fixed full-response budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.fixed_full_budget`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.fixed_full_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With q+1 symbols and q>0, the minimum fixed budget for K≥1 is (q+1)^(K−1). One focus per length-(K−1) prefix attains the bound. The budget is zero when the word is empty or the alphabet has one symbol.

**Theorem 1.6 (Minimum fixed depth-only budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.fixed_depth_budget`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.fixed_depth_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With q+1 symbols and K≥1, the minimum fixed depth-only budget is q(q+1)^(K−1). Omit one word from each prefix class. The budget is zero when the word is empty or the alphabet has one symbol.

**Theorem 1.7 (Minimum adaptive depth-only budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth_adaptive_budget`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth_adaptive_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With q+1 symbols and length K, deterministic adaptive identification from depth-only responses has worst-case budget exactly qK, measured on the transcripts actually produced by hidden words.

After each response the candidate words form a product of allowed-symbol sets. The total of their sizes minus one per coordinate starts at qK. A query chosen from the product either identifies the word or deletes at least one candidate symbol. For the lower bound, answer at the first coordinate that can disagree. That response keeps all earlier candidates and removes at most one symbol, so a nontrivial product remains until the required number of queries.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth_adaptive_budget`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.depth_fixed_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.fixed_depth_budget`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.fixed_full_budget`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.full_fixed_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.projection_peripheral_agreement_iff`
- Dependency: [D5/S1/Words/FoveatedFrontier](../../../../S1/Words/FoveatedFrontier.md)
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../Experiment/PassiveAdaptiveTranscriptUpperBound.md)
