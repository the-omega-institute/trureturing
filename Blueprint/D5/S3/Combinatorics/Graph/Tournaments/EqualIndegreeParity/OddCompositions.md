# Odd compositions and cumulative-sum sets

## Abstract

The ordered odd compositions of a positive total give Fibonacci-many distinct cumulative-sum sets.

**Definition 1.1 (Cumulative-sum set of an odd composition).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.boundaries`

*Formalization.* `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.boundaries` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An odd composition of m is a Mathlib ordered composition whose positive parts are all odd. Its boundary set consists of the cumulative sums in Fin (m + 1), including zero and m.

**Theorem 1.2 (Fibonacci lower bound for families containing all boundary sets).**

Lean statement: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.fib_le_card_of_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.fib_le_card_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural m, any finite family containing every boundary set of an odd composition of m has size at least F(m). At m = 0 the lower bound is zero. For positive totals, the recurrence splits on whether the first part is one. The increasing boundaries recover the parts by consecutive differences.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.boundaries`
- Truth anchor: `D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/OddCompositions.fib_le_card_of_mem`
