# Mamede–Santos–Soares Conjecture 5.1

## Abstract

Each singleton commutation-class count belongs to {0,1,2,4}.

**Theorem 1.1 (Singleton commutation class count).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{card}\left(\operatorname{Classes}\left(n, sigma\right)\right) \in \{0, 1, 2, 4\}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count` (`✓ std3`). ∎

*Resolves.* `Problems/mamede-santos-soares-2026-conjecture-five-one` (proved) by `D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mamede-santos-soares-2026-conjecture-five-one","declaration_gid":"D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

For every natural n and every permutation sigma of Fin(n+1), Classes(n,sigma) is the finite subtype of commutation classes with exactly one reduced representative. Its cardinality belongs to {0,1,2,4}. This includes the paper's positive-rank conjecture and rank zero. The empty reduced word represents the identity and forms one singleton class under the definitions. At rank one, both permutations have one singleton class by these definitions, whereas v1 Table 1 lists one permutation with zero and one with one. Both counts belong to the conjectured set.

Reversal sends a singleton word for sigma to one for its inverse. The smallest and largest strands force oriented runs. For exchanged extreme positions every word has at least one eligible endpoint slot, each with at most one word. Choosing an eligible slot for each word gives an injection into the four slots. Exactly three words force two opposing extremes at the same end. If the pair is at the final end, reverse both words for the inverse permutation and apply the same starting-extreme argument. Either case forces the permutation to be an involution. Reversal on three words then fixes a palindrome, which represents the outer transposition. In that fibre every word starts at an extreme, so there are at most two.

In the remaining orientation, an endpoint run of one letter forces uniqueness. Interior runs yield the source excursion. If j<i, the independent outer words are uniquely determined. If i≤j, the excursion is nonoscillating and deletion equates the whole fibre with a strictly shorter one. Induction on representative length transfers both the upper bound and the exclusion of three.

## References

- Truth anchor: `D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count`
- Dependency: [D5/S1/Words/Permutations/Mamede/CommutationClasses](CommutationClasses.md)
- Dependency: [D5/S1/Words/Permutations/Mamede/ExcursionSpikes](ExcursionSpikes.md)
- Dependency: [D5/S1/Words/Permutations/MamedeDeletionEquiv](../MamedeDeletionEquiv.md)
