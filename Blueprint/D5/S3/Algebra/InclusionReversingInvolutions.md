# Inclusion-reversing involutions of a power set

## Abstract

Operators on subsets that reverse inclusion and undo themselves: each is the complement of the preimage under an involution of the points, and the number of subsets it fixes.

The letters S and T stand for subsets of X, given by Boolean membership functions, and k for an operator that sends subsets to subsets. Two subsets are equal when they have the same members, and compl(S) is the complement of S. The operator is antitone when S ⊆ T implies k(T) ⊆ k(S), and involutive when k(k(S)) = S for all S.

For a map s from X to X the statement shape(k, s) says that k(S) consists of the points x with s(x) not in S, for every S. The statement noSingletonToCompl(k) says that k sends no subset with exactly one point to its complement. The statement finite(X) includes a Boolean equality test for the points, and size(X) is their number.

Subsets are Boolean for a reason. If the predicates on a type with a point have an antitone and involutive operator, then every proposition is true or false; the library proves this in Omega.DeMorgan.excluded_middle_of_antitone_involutive.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The operator is the complement of a preimage).**

$$\operatorname{finite}\left(X\right) \Rightarrow {(\forall k, \left(\operatorname{antitone}\left(k\right) \land \operatorname{involutive}\left(k\right)\right) \Leftrightarrow {(\exists s, \left({(\forall x, \operatorname{s}\left(\operatorname{s}\left(x\right)\right) = x)} \land \operatorname{shape}\left(k, s\right)\right) \land {(\forall t, \operatorname{shape}\left(k, t\right) \Rightarrow t = s)})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/InclusionReversingInvolutions.shape_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right side says that there is exactly one map s with the shape, and that this map is an involution.

This is Omega.DeMorgan.antitone_involutive_iff.

**Theorem 1.2 (When the operator fixes a subset).**

$$\operatorname{finite}\left(X\right) \Rightarrow {(\forall k, \left(\operatorname{antitone}\left(k\right) \land \operatorname{involutive}\left(k\right)\right) \Rightarrow \left({(\exists S, \operatorname{k}\left(S\right) = S)} \Leftrightarrow \operatorname{noSingletonToCompl}\left(k\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/InclusionReversingInvolutions.fixed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under an involution s of the points, the right side says that s moves every point.

This is Omega.DeMorgan.exists_fixed_iff.

**Theorem 1.3 (The same for types that may be infinite).**

$$\left(\left(\operatorname{equalityTest}\left(X\right) \land \operatorname{tournament}\left(X\right)\right) \land \operatorname{selection}\left(X\right)\right) \Rightarrow \left({(\forall k, \left(\operatorname{antitone}\left(k\right) \land \operatorname{involutive}\left(k\right)\right) \Leftrightarrow {(\exists s, \left({(\forall x, \operatorname{s}\left(\operatorname{s}\left(x\right)\right) = x)} \land \operatorname{shape}\left(k, s\right)\right) \land {(\forall t, \operatorname{shape}\left(k, t\right) \Rightarrow t = s)})})} \land {(\forall k, \left(\operatorname{antitone}\left(k\right) \land \operatorname{involutive}\left(k\right)\right) \Rightarrow \left({(\exists S, \operatorname{k}\left(S\right) = S)} \Leftrightarrow \operatorname{noSingletonToCompl}\left(k\right)\right))}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/InclusionReversingInvolutions.shape_and_fixed_iff_of_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three hypotheses are a Boolean equality test, a Boolean function that puts any two different points in exactly one order, and functions that pick a true entry in every row of a Boolean table without an empty row. With excluded middle and the axiom of choice every type has all three.

The clauses are Omega.DeMorgan.antitone_involutive_iff_of_selects and exists_fixed_iff_of_selects.

**Theorem 1.4 (The number of fixed subsets).**

$$\operatorname{size}\left(X\right) = n \Rightarrow {(\forall k, \left(\operatorname{antitone}\left(k\right) \land \operatorname{involutive}\left(k\right)\right) \Rightarrow \left(\left(\operatorname{noSingletonToCompl}\left(k\right) \land {(\exists h, n = h + h \land \operatorname{numberOfFixedSubsets}\left(k\right) = 2^{h})}\right) \lor \left(\left(\neg \operatorname{noSingletonToCompl}\left(k\right)\right) \land \operatorname{numberOfFixedSubsets}\left(k\right) = 0\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/InclusionReversingInvolutions.fixed_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the operator fixes a subset, the number of points is therefore even. On six points the number of fixed subsets is 8 or 0. On the empty type there is one operator, and it fixes the one subset.

This is Omega.DeMorgan.card_fixed.

**Theorem 1.5 (The number of fixed subsets is the square root of the number of subsets).**

$$\operatorname{size}\left(X\right) = n \Rightarrow {(\forall k, f, \left(\left(\operatorname{antitone}\left(k\right) \land \operatorname{involutive}\left(k\right)\right) \land \operatorname{numberOfFixedSubsets}\left(k\right) = f\right) \Rightarrow \left(f^{2} = 2^{n} \Leftrightarrow \operatorname{noSingletonToCompl}\left(k\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/InclusionReversingInvolutions.fixed_count_sq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number f is given as a hypothesis. It exists by the preceding theorem.

This is Omega.DeMorgan.card_fixed_sq_iff.

## References

- Truth anchor: `D5/S3/Algebra/InclusionReversingInvolutions.fixed_count`
- Truth anchor: `D5/S3/Algebra/InclusionReversingInvolutions.fixed_count_sq_iff`
- Truth anchor: `D5/S3/Algebra/InclusionReversingInvolutions.fixed_iff`
- Truth anchor: `D5/S3/Algebra/InclusionReversingInvolutions.shape_and_fixed_iff_of_selection`
- Truth anchor: `D5/S3/Algebra/InclusionReversingInvolutions.shape_iff`
