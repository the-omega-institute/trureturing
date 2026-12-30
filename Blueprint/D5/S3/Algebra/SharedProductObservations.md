# Shared subtrees in perturbed group products

## Abstract

Shared evaluated subtrees do not contribute their internal errors to the comparison of two product observations.

**Theorem 1.1 (Error bound for appending a word).**

Lean statement: `D5/S3/Algebra/SharedProductObservations.append_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SharedProductObservations.append_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a monoid with a bi-invariant pseudometric, a trace records exact inputs, observed values and local nonnegative radii. A radius at an internal node compares its observed value with the product of its two observed child values. A radius at a leaf compares the input with the observed leaf value.

Replace shared evaluated subtrees by leaves with their observed values and radius zero. The two upper trees use the same ordered list of shared values, with the second appending the observed value of a noisy suffix evaluation. The distance from the first observed endpoint multiplied by the exact suffix product to the second observed endpoint is bounded by the sum of both upper budgets and the suffix budget. No bound inside a sealed subtree is needed.

**Theorem 1.2 (Comparison after changing one tail).**

Lean statement: `D5/S3/Algebra/SharedProductObservations.compare_tails`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SharedProductObservations.compare_tails` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a group, for two evaluations with equal leaf counts and aligned splits outside the shared prefix blocks, seal each maximal subtree lying wholly in the shared prefix. Its observed value must agree between the two evaluations. The shortened input words have the same prefix of sealed values and retain their respective exact suffix inputs.

Multiply the first endpoint on the right by the inverse of the first exact suffix product and then by the second exact suffix product. The distance to the second endpoint is bounded by the sum of the shortened tree budgets. The result includes an empty prefix or an empty tail.

**Theorem 1.3 (Signed endpoint and candidate word recovery).**

Lean statement: `D5/S3/Algebra/SharedProductObservations.recover`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SharedProductObservations.recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identify endpoints in a monoid modulo a central involution. Compare two valid extensions with the same signed start and the same endpoint class. Each extension has its own shared blocks and its own error budget.

A strict gap between the first exact word product and the second multiplied by the involution, exceeding the sum of the two budgets, forces equality of the signed endpoints. To force equality of candidate labels, require that for different labels both signed distances between the products exceed that sum. Word recovery uses this different-label condition even when a same-word opposite-sign gap is unavailable.

## References

- Truth anchor: `D5/S3/Algebra/SharedProductObservations.append_bound`
- Truth anchor: `D5/S3/Algebra/SharedProductObservations.compare_tails`
- Truth anchor: `D5/S3/Algebra/SharedProductObservations.recover`
