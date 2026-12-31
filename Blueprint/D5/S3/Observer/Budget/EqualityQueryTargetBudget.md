# Equality queries for a target label

## Abstract

The exact equality query budget for recovering a target label is the candidate count minus the largest target fiber.

**Theorem 1.1 (Exact target recovery budget).**

Lean statement: `D5/S3/Observer/Budget/EqualityQueryTargetBudget.budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EqualityQueryTargetBudget.budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unknown state belongs to a finite candidate set. Each query asks whether the state equals a chosen center. A deterministic policy can stop early, repeat centers, and query outside the candidate set. It recovers the target label when states with the same transcript have the same label. The budget counts every query made on a candidate state.

The least budget is the candidate count minus the largest number of candidates sharing a target label. The same minimum holds for a fixed batch. On the empty set the maximum fiber size and the budget are both zero.

For the lower bound, keep the no branch whenever a candidate remains on it. Each such query removes at most one candidate. If no candidate would remain on that branch, the surviving set already consists of the queried point. The resulting nonempty set lies in one transcript fiber and therefore in one target fiber.

For attainment, query the complement of a largest target fiber. A positive answer determines the state. If every answer is negative, the state lies in the chosen fiber and its target label is determined. The adaptive witness uses the existing early-stopping equality scan with one representative of the omitted fiber as its last entry. Every omitted candidate follows that representative’s path.

## References

- Truth anchor: `D5/S3/Observer/Budget/EqualityQueryTargetBudget.budget_iff`
- Dependency: [D5/S3/Observer/Budget/EqualityQueryScheduleNormalForm](EqualityQueryScheduleNormalForm.md)
