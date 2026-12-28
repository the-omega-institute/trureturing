# Strict pointwise majority of permutations

## Abstract

Strict pointwise majorities of distinct permutations define a unique permutation and impose a bound on aggregate agreement.

Take a set of m distinct permutations of an n-element set. At every input suppose some image receives more than half of the votes. Two distinct inputs cannot assign a strict majority to the same image because their voter sets would be disjoint.

**Theorem 1.1 (Unique majority and the agreement bound).**

Lean statement: `D5/S3/Combinatorics/Permutation/StrictPermutationMajority.strict_majority_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/StrictPermutationMajority.strict_majority_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The majority images form a unique permutation. For every natural cutoff t, the necessary bound is n times (floor(m/2) + 1) at most m times t plus the sum over d from 0 to n of choose(n,d) times the number of derangements of d elements times max(0,n−d−t). If the bound fails at any cutoff, some input has no strict-majority image.

Count agreements with the majority permutation by inputs and by voters. After truncation at t, distinct voters contribute at most the total excess among all permutations. The permutations at distance d from the majority correspond to a choice of d positions and a derangement on those positions. The result includes an empty input set.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/StrictPermutationMajority.strict_majority_bound`
