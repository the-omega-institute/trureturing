# De Morgan Involutions of a Power Set

## Abstract

Classify the order-reversing involutions of a power set by involutions of the underlying type, and count their fixed sets.

**Theorem 1.1 (Classification by point involutions).**

Lean statement: `D5/S3/Algebra/DeMorganInvolutions.antitone_involutive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/DeMorganInvolutions.antitone_involutive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be any type and let k be a map from subsets of X to subsets of X. Then k reverses inclusion and is its own inverse if and only if there is a map s from X to X that is its own inverse, for which k(S) is the complement of the preimage of S under s for every S, and which is the only map from X to X satisfying this formula.

An order-reversing involution exchanges complements of singletons with singletons, because the former are the maximal proper subsets and the latter the minimal nonempty ones. Let s(x) be the point of k applied to the complement of {x}. Then s(x) lies in S if and only if x lies outside k(S), which is the stated formula. Applying it twice to {x} gives s(s(x)) = x. The same formula determines s, and the converse is direct.

**Theorem 1.2 (Existence of fixed sets).**

Lean statement: `D5/S3/Algebra/DeMorganInvolutions.exists_fixed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/DeMorganInvolutions.exists_fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let k be an inclusion-reversing map on the subsets of X that is its own inverse. Some subset S satisfies k(S) = S if and only if, for every x, the set k({x}) differs from the complement of {x}.

Let s be the point involution of the classification. Then k({x}) is the complement of {s(x)}, so the condition says that s moves every point. A set S is fixed exactly when it contains one of x and s(x) and not the other, for every x. This is impossible when s(x) = x. If s moves every point, choose a well-order of X and take the points that are smaller than their partners. The assumption that k is its own inverse is needed: complementing preimages under a cyclic permutation of three points reverses inclusion, sends no singleton to its complement and fixes no set.

**Theorem 1.3 (The number of fixed sets).**

Lean statement: `D5/S3/Algebra/DeMorganInvolutions.card_fixed_sq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/DeMorganInvolutions.card_fixed_sq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X be finite and let k be an inclusion-reversing map on the subsets of X that is its own inverse. The square of the number of subsets S with k(S) = S equals 2 to the power of the cardinality of X if and only if, for every x, the set k({x}) differs from the complement of {x}.

If some k({x}) is the complement of {x}, there are no fixed sets and the square is 0. Otherwise let s be the point involution and fix one set T with k(T) = T. It meets every pair consisting of x and s(x) in one point, so s identifies T with its complement and X has 2|T| elements. A fixed set is determined by its intersection with T, and every subset of T occurs. Hence there are 2 to the |T| fixed sets. For the exchange of the two entries in each of n bit pairs, X has 2n elements and there are 2 to the n fixed sets, those in which each pair has different entries. Finiteness of X is needed when infinite sets are given cardinality 0, since the square is then 0 and the power of 2 is 1.

## References

- Truth anchor: `D5/S3/Algebra/DeMorganInvolutions.antitone_involutive_iff`
- Truth anchor: `D5/S3/Algebra/DeMorganInvolutions.card_fixed_sq_iff`
- Truth anchor: `D5/S3/Algebra/DeMorganInvolutions.exists_fixed_iff`
