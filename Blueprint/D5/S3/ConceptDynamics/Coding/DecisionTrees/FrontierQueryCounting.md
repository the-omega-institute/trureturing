# Counting first-disagreement responses

## Abstract

Sharp reachable-transcript and fixed-response counts for full first-disagreement answers.

**Definition 1.1 (Adaptive capacity).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.capacity`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.capacity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The capacity M(n,b) for q+1 symbols is the sum of binomial(n,i) q^i over i from 0 to b.

**Theorem 1.2 (Initial values and Pascal recurrence).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.capacity_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.capacity_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero length and zero budget each give one transcript. The recurrence is M(n+1,b+1) = M(n,b+1) + q M(n,b).

**Theorem 1.3 (Sharp adaptive transcript count).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_adaptive_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_adaptive_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among deterministic protocols whose actual transcript length is at most b for every hidden word, the maximum number of distinct transcripts for length n is M(n,b). Each transcript includes the queries and their actual dependent responses.

On a fixed-prefix candidate set, a query contradicting that prefix gives a constant answer. A query extending the prefix splits off an exact match and, at each remaining position, q cylinders for the possible different symbols. Those branches use one fewer query. Replacing the guessed symbol by the reported one yields a continuation in its cylinder and attains each bound.

**Theorem 1.4 (Minimum adaptive full-response budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_adaptive_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_adaptive_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least two symbols the sharp budget to identify the entire length-n word is n. At that depth all words can yield distinct transcripts, and below it the capacity is strictly less than the number of words. One-symbol alphabets and empty words require zero queries.

**Theorem 1.5 (Exact joint image for a fixed family).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.joint_count`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.joint_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each depth d below the length, count the distinct length-d prefixes extended by the family. The number of distinct joint responses is one plus q times the sum of these prefix counts. The formula includes the empty family, whose response is constant.

For a nonempty family, split the hidden words by their first symbol. The queries starting with that symbol give the remaining response family, while the others report an immediate disagreement. The joint images for two different first symbols are disjoint. Induction adds exactly q per covered prefix.

**Theorem 1.6 (Sharp joint image under a fixed budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_fixed_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_fixed_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At most b fixed queries give at most one plus q times the sum, over depths d below n, of min(b,(q+1)^d). This is attained simultaneously at every depth by taking the first min(b,(q+1)^n) words in radix order with the first symbol as the least significant digit. Their prefixes are the residues modulo (q+1)^d.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.capacity`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.capacity_recurrence`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_adaptive_optimum`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_adaptive_recovery`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.full_fixed_optimum`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.joint_count`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification](FrontierQueryIdentification.md)
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../Experiment/PassiveAdaptiveTranscriptUpperBound.md)
