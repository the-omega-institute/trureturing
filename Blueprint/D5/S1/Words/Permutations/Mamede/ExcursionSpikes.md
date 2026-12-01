# Segment lengths of an interior excursion

## Abstract

An interior three-run excursion forces nonoscillation.

**Theorem 1.1 (Consecutive words as list chains).**

$$\forall w \in \operatorname{List}\left(Nat\right),\; \operatorname{consecutive}\left(w\right) \iff \operatorname{IsChain}\left(w, \operatorname{fun} (x: Nat) (y: Nat) \mapsto x + 1 = y \lor y + 1 = x\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Permutations/Mamede/ExcursionSpikes.consecutive_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

IsChain checks the relation between successive letters of the list. The relation says that either letter is exactly one greater than the other. The equivalence covers every natural-number word, including the empty word and singletons where both conditions hold vacuously. The list-chain form is used in the quotient, run and length arguments.

**Theorem 1.2 (An interior excursion is nonoscillating).**

$$\forall m \in Nat,\; \forall M \in Nat,\; \forall i \in Nat,\; \forall j \in Nat,\; \forall w \in \operatorname{List}\left(Nat\right),\; \forall p \in \operatorname{List}\left(Nat\right),\; \forall q \in \operatorname{List}\left(Nat\right),\; m < i \land i < M \land m < j \land j < M \land \operatorname{sourceShape}\left(m, M, i, j, w, p, q\right) \land \operatorname{consecutive}\left(w\right) \implies \neg (\operatorname{Increasing}\left(\operatorname{Lengths}\left(w\right)\right) \lor \operatorname{Increasing}\left(\operatorname{reverse}\left(\operatorname{Lengths}\left(w\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Permutations/Mamede/ExcursionSpikes.shaped_word_nonoscillating` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ricardo Mamede, Jose Luis Santos, Diogo Soares (2026). *Maximum number of one-element commutation classes of a permutation*. DOI: [10.48550/arXiv.2601.09395](https://doi.org/10.48550/arXiv.2601.09395).

*Commentary.*

The source shape records a descent from j to m, an ascent from m to M, and a descent from M to i, with support bounds on the outer words. When both i and j are interior to the support interval, j, m, M, and i are four successive spikes, including word endpoints where applicable. The corresponding lengths j−m, M−m, and M−i have a strict middle maximum. Lengths(w) is the list of segment lengths between successive spikes, and Increasing denotes weak increase.

## References

- Truth anchor: `D5/S1/Words/Permutations/Mamede/ExcursionSpikes.consecutive_chain`
- Truth anchor: `D5/S1/Words/Permutations/Mamede/ExcursionSpikes.shaped_word_nonoscillating`
- Dependency: [D5/S1/Words/Permutations/MamedeAdjacentWords](../MamedeAdjacentWords.md)
