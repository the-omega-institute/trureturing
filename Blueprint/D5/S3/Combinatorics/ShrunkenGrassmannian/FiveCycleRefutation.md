# Asymptotic refutation of the five-cycle formula

## Abstract

The five-cycle clause of CayleyPy-4 Conjecture 16 fails at arbitrarily large parameters under both readings of the diameter.

The four-cycle counterexample already refutes Conjecture 16 under both readings. See `D5/S3/Combinatorics/ShrunkenGrassmannianConjectureSixteenRefutation.result`. The result below also rules out the eventual equality for the five-cycle formula alone.

**Definition 1.1 (The eventual five-cycle formula).**

$$claim \Leftrightarrow ((\exists C \in \mathbb{N},\; \forall L \in \mathbb{N},\; \forall N \in \mathbb{N},\; (\left(C \le L \land C \le N - L\right) \land \left(L \le N \land 5 < N\right)) \Rightarrow \operatorname{ecc}\left(5, L, N\right) = \operatorname{formulaFive}\left(L, N\right)) \lor (\exists C \in \mathbb{N},\; \forall L \in \mathbb{N},\; \forall N \in \mathbb{N},\; (\left(C \le L \land C \le N - L\right) \land \left(L \le N \land 5 < N\right)) \Rightarrow \operatorname{diam}\left(5, L, N\right) = \operatorname{formulaFive}\left(L, N\right)))$$

*Formalization.* `D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.claim` (`✓ std3`).

*Citation.* A. Chervov and others (2026). *CayleyPy-4: AI-Holography. Towards analogs of holographic string dualities for AI tasks*. DOI: [10.48550/arXiv.2603.22195](https://doi.org/10.48550/arXiv.2603.22195). URL: <https://arxiv.org/abs/2603.22195v1>.

*Commentary.*

In arXiv:2603.22195v1, section 8.8, pages 73–75, the vertices are binary words of length N with L zeros. A move rotates a window of five consecutive letters in either direction. The paper asserts the formula for sufficiently large N, L and N − L, ranging over both ordered counts. The two readings are the eccentricity at the central word 0^L 1^(N−L) and the all-pairs diameter. A common cutoff suffices since it can be taken at least as large as each individual cutoff.

**Theorem 1.2 (Refutation of eventual equality under either reading).**

$$\neg ((\exists C \in \mathbb{N},\; \forall L \in \mathbb{N},\; \forall N \in \mathbb{N},\; (\left(C \le L \land C \le N - L\right) \land \left(L \le N \land 5 < N\right)) \Rightarrow \operatorname{ecc}\left(5, L, N\right) = \operatorname{formulaFive}\left(L, N\right)) \lor (\exists C \in \mathbb{N},\; \forall L \in \mathbb{N},\; \forall N \in \mathbb{N},\; (\left(C \le L \land C \le N - L\right) \land \left(L \le N \land 5 < N\right)) \Rightarrow \operatorname{diam}\left(5, L, N\right) = \operatorname{formulaFive}\left(L, N\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. Chervov and others (2026). *CayleyPy-4: AI-Holography. Towards analogs of holographic string dualities for AI tasks*. DOI: [10.48550/arXiv.2603.22195](https://doi.org/10.48550/arXiv.2603.22195). URL: <https://arxiv.org/abs/2603.22195v1>.

*Commentary.*

Write a word as a prefix, a window of length k and a suffix. Complement commutes with both rotations. Reversal puts the window at the old suffix length and interchanges the two rotations. Both maps preserve the move budget by induction, and applying either involution twice gives the converse. Complement swaps the zero and one counts. Reverse-complement also sends the central word to the central word with the counts swapped. The sets of admissible move budgets are equal for the corresponding vertex sets and, for eccentricity, the corresponding central words.

For N = 8t + 3, the complementary counts are 4t + 1 and 4t + 2. The indicator term vanishes since N is 3 modulo 4. At the two counts the floor quotients of (LN + 2)/4 are 8t² + 5t + 1 and 8t² + 7t + 2, and those of L²/8 are 2t² + t and 2t² + 2t. The resulting formula values are 4t² + 3t + 1 and 4t² + 3t + 2. Each graph statistic is equal at the two ordered counts, so at least one formula value fails for that statistic. Taking t larger than any given cutoff proves the refutation.

## References

- Truth anchor: `D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/ShrunkenGrassmannian/FiveCycleRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/ShrunkenGrassmannianConjectureSixteenRefutation.result`
- Dependency: [D5/S3/Combinatorics/ShrunkenGrassmannianConjectureSixteenRefutation](../ShrunkenGrassmannianConjectureSixteenRefutation.md)
