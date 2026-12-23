# Induction on the order

## Abstract

Induction on order gives a threshold-preserving permutation-to-tree equivalence.

**Definition 1.1 (Induction on the order).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence.thresholdTreeMatch`

*Formalization.* `D5/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence.thresholdTreeMatch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For h ≤ n, use the shared cut and recurse on the smaller factors. Combine their equivalences on each fiber, including the unary root case and the empty fibers when the bounds are incompatible. The zero-order fiber is a singleton on each side. Specializing to h = 0 gives the unrestricted permutation-to-tree equivalence.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Recursion/PermutationTreeEquivalence.thresholdTreeMatch`
- Dependency: [D5/S3/Combinatorics/Permutation/LinFu/Recursion/MatchedStatistics](MatchedStatistics.md)
