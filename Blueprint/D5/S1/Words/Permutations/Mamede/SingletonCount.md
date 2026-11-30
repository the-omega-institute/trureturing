# Mamede–Santos–Soares Conjecture 5.1

## Abstract

The possible numbers of singleton commutation classes are zero, one, two, and four.

**Theorem 1.1 (Singleton commutation class count).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; 1 \le n \implies \operatorname{card}\left(\operatorname{Classes}\left(n, sigma\right)\right) \in \{0, 1, 2, 4\}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

For positive n and every permutation sigma of Fin(n+1), Classes(n,sigma) is the finite subtype of commutation classes with exactly one reduced representative. Its cardinality belongs to {0,1,2,4}.

Reversal sends a singleton word for sigma to one for its inverse. The smallest and largest strands force oriented runs. For exchanged extreme positions every word occupies one of four endpoint slots, each of which has at most one word. Three occupied slots force opposite starters on one side and hence an involution. Reversal on three words fixes a palindrome, which represents the outer transposition. In that fibre every word starts at an extreme, so there are at most two.

In the remaining orientation, an endpoint run of one letter forces uniqueness. Interior runs yield the source excursion. If j<i, the independent outer words are uniquely determined. If i≤j, the excursion is nonoscillating and deletion equates the whole fibre with a strictly shorter one. Induction on representative length transfers both the upper bound and the exclusion of three.

## References

- Truth anchor: `D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count`
- Dependency: [D5/S1/Words/Permutations/Mamede/CommutationClasses](CommutationClasses.md)
- Dependency: [D5/S1/Words/Permutations/Mamede/ExcursionSpikes](ExcursionSpikes.md)
- Dependency: [D5/S1/Words/Permutations/MamedeDeletionEquiv](../MamedeDeletionEquiv.md)
