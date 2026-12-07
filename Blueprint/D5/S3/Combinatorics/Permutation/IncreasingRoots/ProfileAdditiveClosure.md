# Additive Closure of Increasing-Root Profiles

## Abstract

Two feasible root counts force every proper divisor count in their nonnegative additive span.

**Definition 1.1 (Nonnegative additive span).**

Lean statement: `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.InPair`

*Formalization.* `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.InPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A natural number c is in the span of a and b if there are natural coefficients u and v with u times a plus v times b equal to c.

**Theorem 1.2 (Additively forced roots).**

Lean statement: `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.root_profile_of_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.root_profile_of_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation of n ranks, suppose its proper-root profile contains a and b. A count c with 1 < c < n and c dividing n is in the same profile if it lies in the nonnegative additive span of a and b.

Use the increasing subsets of the positions as the hereditary family and the two root partitions as the source partitions. The finite Hall construction gives c disjoint increasing parts of size n/c, which are a c-root.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.InPair`
- Truth anchor: `D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.root_profile_of_pair`
- Dependency: [D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification](ExactClassification.md)
- Dependency: [D5/S3/Combinatorics/SetFamily/HereditaryAdditive](../../SetFamily/HereditaryAdditive.md)
