# Score and payoff recurrences

## Abstract

The separate score and payoff recurrences describe the same legal moves.

**Theorem 1.1 (The score evaluator satisfies the zero-sum recurrence).**

Lean statement: `D5/S3/Combinatorics/Games/SubtractionGameRecurrence.actual_score`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/SubtractionGameRecurrence.actual_score` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The score at a terminal heap is zero. At a nonterminal heap it is the maximum over legal moves of the move size minus the score at the strictly smaller heap. The array prefix invariant identifies each lookup with that smaller heap's score.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/SubtractionGameRecurrence.actual_score`
- Dependency: [D5/S0/Certificates/SelfInterestConventionDeviationGain](../../../S0/Certificates/SelfInterestConventionDeviationGain.md)
