# Singleton commutation classes of reduced words

## Abstract

The finite quotient by elementary commutations and its singleton classes.

**Definition 1.1 (Reduced word fibre).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{ReducedWords}\left(n, sigma\right) = \{w: \operatorname{List}\left(Nat\right) \mid \operatorname{reducedWord}\left(n, w\right) \land \operatorname{wordProduct}\left(n, w\right) = sigma\}$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.ReducedWords` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The fibre consists of shortest valid adjacent-swap words for sigma.

**Definition 1.2 (Elementary commutation).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \forall w \in \operatorname{ReducedWords}\left(n, sigma\right),\; \forall v \in \operatorname{ReducedWords}\left(n, sigma\right),\; \operatorname{commutationStep}\left(w, v\right) \iff \exists p \in \operatorname{List}\left(Nat\right),\; \exists q \in \operatorname{List}\left(Nat\right),\; \exists i \in Nat,\; \exists j \in Nat,\; \operatorname{val}\left(w\right) = \operatorname{join}\left(p, i, j, q\right) \land \operatorname{val}\left(v\right) = \operatorname{join}\left(p, j, i, q\right) \land (i + 1 < j \lor j + 1 < i)$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.commutationStep` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The operation join concatenates p, the indicated two letters, and q. A move swaps those letters when their indices differ by more than one.

**Definition 1.3 (Commutation quotient).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{ClassQuotient}\left(n, sigma\right) = \operatorname{Quot}\left(\operatorname{commutationStep}\left(n, sigma\right)\right)$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.ClassQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The quotient identifies two reduced words when an elementary sequence of commutations connects them.

**Definition 1.4 (One-element classes).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{SingletonClasses}\left(n, sigma\right) = \{c: \operatorname{ClassQuotient}\left(n, sigma\right) \mid \operatorname{card}\left(\{w: \operatorname{ReducedWords}\left(n, sigma\right) \mid \operatorname{class}\left(w\right) = c\}\right) = 1\}$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.SingletonClasses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The cardinality condition counts actual reduced representatives of each quotient class.

**Definition 1.5 (Finite reduced word fibre).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{Finite}\left(\operatorname{ReducedWords}\left(n, sigma\right)\right)$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.finiteReducedWords` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

Every representative in a nonempty reduced fibre has the same length and uses a finite alphabet.

**Definition 1.6 (Finite class fibre).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{Finite}\left(\operatorname{SingletonClasses}\left(n, sigma\right)\right)$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.finiteSingletonClasses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The class quotient is the image of the finite reduced word fibre.

**Definition 1.7 (Consecutive words and singleton classes).**

$$\forall n \in Nat,\; \forall sigma \in \operatorname{Perm}\left(\operatorname{Fin}\left(n + 1\right)\right),\; \operatorname{Equiv}\left(\{w: \operatorname{List}\left(Nat\right) \mid \operatorname{singletonWord}\left(n, sigma, w\right)\}, \operatorname{SingletonClasses}\left(n, sigma\right)\right)$$

*Formalization.* `D5/S1/Words/Permutations/Mamede/CommutationClasses.singletonClassEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The map sends a word to its quotient class. Consecutive words have no first commutation available. Any reduced word with a nonconsecutive neighboring pair admits a commutation to a distinct representative.

## References

- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.ClassQuotient`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.ReducedWords`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.SingletonClasses`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.commutationStep`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.finiteReducedWords`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.finiteSingletonClasses`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/CommutationClasses.singletonClassEquiv`
- Dependency: [D5/S1/Words/Permutations/Mamede/ExcursionSpikes](ExcursionSpikes.md)
- Dependency: [D5/S1/Words/Permutations/MamedeAdjacentWords](../MamedeAdjacentWords.md)
