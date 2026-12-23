# De Morgan Involutions of a Power Set

## Abstract

Classify the order-reversing involutions of a power set by involutions of the underlying type, and count their fixed sets.

**Theorem 1.1 (Classification by point involutions).**

Lean statement: `D5/S3/Algebra/DeMorganInvolutions.antitone_involutive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/DeMorganInvolutions.antitone_involutive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be any type and let k be a map from subsets of X to subsets of X. Then k reverses inclusion and is its own inverse if and only if there is a unique map s from X to X such that s is its own inverse and, for every S, the set k(S) is the complement of the preimage of S under s.

An order-reversing involution exchanges complements of singletons with singletons, because the former are the maximal proper subsets and the latter the minimal nonempty ones. Let s(x) be the point of k applied to the complement of {x}. Then s(x) lies in S if and only if x lies outside k(S), which is the stated formula. Applying it twice to {x} gives s(s(x)) = x. The same formula determines s, and the converse is direct.

**Theorem 1.2 (Existence of fixed sets).**

Lean statement: `D5/S3/Algebra/DeMorganInvolutions.exists_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/DeMorganInvolutions.exists_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let s be an involution of X. Some subset S equals the complement of its preimage under s if and only if s moves every point of X.

A set S is fixed exactly when it contains one of x and s(x) and not the other, for every x. This is impossible when s(x) = x. If s moves every point, choose a well-order of X and take the points that are smaller than their partners.

**Theorem 1.3 (The number of fixed sets).**

Lean statement: `D5/S3/Algebra/DeMorganInvolutions.card_fixed_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/DeMorganInvolutions.card_fixed_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be finite and let s be an involution of X that moves every point. The square of the number of subsets S equal to the complement of their preimage under s is 2 to the power of the cardinality of X.

Fix one such set T. It meets every pair consisting of x and s(x) in one point, so s identifies T with its complement and X has 2|T| elements. A fixed set is determined by its intersection with T, and every subset of T occurs. Hence there are 2 to the |T| fixed sets. For the exchange of the two entries in each of n bit pairs, X has 2n elements and there are 2 to the n fixed sets, those in which each pair has different entries.

## References

- Truth anchor: `D5/S3/Algebra/DeMorganInvolutions.antitone_involutive_iff`
- Truth anchor: `D5/S3/Algebra/DeMorganInvolutions.card_fixed_sq`
- Truth anchor: `D5/S3/Algebra/DeMorganInvolutions.exists_fixed_iff`
