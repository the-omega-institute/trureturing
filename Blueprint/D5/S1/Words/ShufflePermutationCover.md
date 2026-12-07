# An Exponential Lower Bound for Shuffle Permutation Covers on Eight Letters

## Abstract

Eight letters suffice to refute the linear bound for shuffle permutation covers.

**Definition 1.1 (Splitting into similar subsequences).**

$$\forall k \in Nat,\; \forall n \in Nat,\; \forall w \in \left(\operatorname{Fin}\left(n + n\right) \to \operatorname{Fin}\left(k\right)\right),\; \forall g \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; \operatorname{Similar}\left(w, g\right) \Leftrightarrow \left(\exists s \in \operatorname{Finset}\left(\operatorname{Fin}\left(n + n\right)\right),\; \exists hs \in \left(\operatorname{card}\left(s\right) = n\right),\; \exists ht \in \left(\operatorname{card}\left(\operatorname{compl}\left(s\right)\right) = n\right),\; \left(\left(\forall i \in \operatorname{Fin}\left(n\right),\; w\left(\operatorname{orderEmbOfFin}\left(s, hs, i\right)\right) = w\left(\operatorname{orderEmbOfFin}\left(\operatorname{compl}\left(s\right), ht, g\left(i\right)\right)\right)\right) \lor \left(\forall i \in \operatorname{Fin}\left(n\right),\; w\left(\operatorname{orderEmbOfFin}\left(\operatorname{compl}\left(s\right), ht, i\right)\right) = w\left(\operatorname{orderEmbOfFin}\left(s, hs, g\left(i\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Words/ShufflePermutationCover.Similar` (`✓ std3`).

*Citation.* Jarosław Grytczuk, Bartłomiej Pawlik, Mariusz Pleszczyński (2024). *Variations on shuffle squares*. DOI: [10.48550/arXiv.2308.13882](https://doi.org/10.48550/arXiv.2308.13882). URL: <https://arxiv.org/abs/2308.13882v2>.

*Commentary.*

The first position set and its complement each have cardinality n. Their increasing enumerations read both subwords in the original input order. The pointwise disjunction is exactly the paper's two orientations of γ-similarity, with the positional action γ(W) at i equal to W at γ(i). See Section 2.1, printed pages 3–4 of arXiv:2308.13882v2.

**Definition 1.2 (Conjecture 3).**

$$claim \Leftrightarrow \left(\forall k \in Nat,\; \exists C \in Nat,\; \forall n \in Nat,\; 0 < n \Rightarrow \left(\exists X \in \operatorname{Finset}\left(\operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right)\right),\; \operatorname{card}\left(X\right) \le C \cdot n \land \left(\forall w \in \left(\operatorname{Fin}\left(n + n\right) \to \operatorname{Fin}\left(k\right)\right),\; \left(\forall a \in \operatorname{Fin}\left(k\right),\; \operatorname{Even}\left(\operatorname{count}\left(\operatorname{ofFn}\left(w\right), a\right)\right)\right) \Rightarrow \left(\exists g \in \operatorname{Perm}\left(\operatorname{Fin}\left(n\right)\right),\; g \in X \land \operatorname{Similar}\left(w, g\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Words/ShufflePermutationCover.claim` (`✓ std3`).

*Citation.* Jarosław Grytczuk, Bartłomiej Pawlik, Mariusz Pleszczyński (2024). *Variations on shuffle squares*. DOI: [10.48550/arXiv.2308.13882](https://doi.org/10.48550/arXiv.2308.13882). URL: <https://arxiv.org/abs/2308.13882v2>.

*Commentary.*

Section 2.4, printed page 8 of arXiv:2308.13882v2, asserts that for every k there is a constant cₖ with mₖ(n) ≤ cₖ n for every n ≥ 1. The minimum-cover inequality becomes existence of a finite family X of at most Cn permutations covering all even words of length 2n. Evenness means each letter has even multiplicity. A real upper bound can be rounded up to a natural one. The length-four examples for m₂(2) in Proposition 2 confirm the half-length convention.

**Theorem 1.3 (The eight-letter obstruction).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ShufflePermutationCover.result` (`✓ std3`). ∎

*Resolves.* `Problems/grytczuk-pawlik-pleszczynski-shuffle-permutation-cover` (refuted) by `D5/S1/Words/ShufflePermutationCover.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"grytczuk-pawlik-pleszczynski-shuffle-permutation-cover","declaration_gid":"D5/S1/Words/ShufflePermutationCover.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Commentary.*

Take the alphabet of size eight and write n = m + 3. There are 256 parity vectors for the letter counts of a half-word. Some class contains at least 8^m half-words. Concatenating two words in that class gives at least 64^m distinct even words. A covering permutation, a position subset, its ordered letters and a direction bit determine a covered word, giving at most 2|X|·32^n covered words. A cover of size at most Cn then forces 2^m ≤ 65536 C(m + 3). The proof takes m = 2(65536 C + 4) and contradicts this inequality.

## References

- Truth anchor: `D5/S1/Words/ShufflePermutationCover.Similar`
- Truth anchor: `D5/S1/Words/ShufflePermutationCover.claim`
- Truth anchor: `D5/S1/Words/ShufflePermutationCover.result`
