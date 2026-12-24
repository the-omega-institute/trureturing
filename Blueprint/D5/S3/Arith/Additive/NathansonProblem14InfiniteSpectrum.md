# Infinite sum intersection spectra over the nonnegative integers

## Abstract

Every set of positive integers containing one is a sum intersection spectrum over the nonnegative integers for every infinite index set.

**Theorem 1.1 (Every positive spectrum containing one is realized).**

$$\forall (X : \operatorname{Set}\left(\mathbb{N}\right)) (hzero : \neg (0 \in X)) (hone : 1 \in X) (Q : \operatorname{Type} u) [\operatorname{Infinite}\left(Q\right)], \exists (A : Q \to \operatorname{Set}\left(\mathbb{N}\right)), \operatorname{Set}.\operatorname{Infinite}\left((\operatorname{Set}.\operatorname{range}\left(A\right))\right) \land X = \{h : \mathbb{N} \mid 0 < h \land \operatorname{fold}\left(h, (\operatorname{Set}.\operatorname{iInter}\left((\operatorname{fun} (q : Q) \mapsto A\left(q\right))\right))\right) = \operatorname{Set}.\operatorname{iInter}\left((\operatorname{fun} (q : Q) \mapsto \operatorname{fold}\left(h, (A\left(q\right))\right))\right)\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result` (`✓ std3`). ∎

*Resolves.* `Problems/nathanson-2026-problem14-infinite-spectrum` (proved) by `D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nathanson-2026-problem14-infinite-spectrum","declaration_gid":"D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

Nathanson asks in arXiv:2604.04781v3, p. 13, “With respect to the additive abelian semigroup ℕ₀, is there an infinite set X of positive integers with 1 ∈ X such that X ∉ H_Q(ℕ₀)?” The answer is no for every infinite Q. For each X ⊆ ℕ with 0 ∉ X and 1 ∈ X, the theorem constructs a family A with infinite range and spectrum X. Its positive h-fold sumsets use exactly h summands, with repetitions allowed, as on pp. 1–2.

Start with B = E = {0}. At each stage the sets B and E are finite, their intersection C contains 0 and their common maximum M, and hE = hC for h ≥ K. Examine the orders d = 2, 3, …, leaving the pair fixed whenever d ∈ X. For an omitted d, choose L > (K + d)M and put w = d(d + 1)L. Adjoin the common intervals [dL, dL + M] and [w + 1, 2(w + 1)] to both sets. Adjoin (d + 1)L to B and w to E.

Below w, a representation using a summand x in the first new interval can absorb any old E summand e. Replace x and e by x + e and 0 if x + e ≤ dL + M, or by x + e − M and M otherwise. Both replacements preserve the sum and the number of terms. A representation using only old E summands is a common sum at orders h ≥ K. At smaller orders its value is below L and any representation on either side uses only old elements.

The value w is a new witness precisely at h = d. It is the sum of d copies of (d + 1)L on the B side and is available on the E side with zero padding. Common representations first attain it with d + 1 copies of dL. Above w the upper common interval and zero padding cover every possible sum. The new stability threshold is max(K, d + 1). Every old witness is bounded by KM, and all newly added common elements exceed KM.

Take the increasing unions of B and E. A finite tuple of summands in a union already occurs at a finite stage, so equality at all stages gives equality in the limit. Each failure witness persists because subsequent common elements exceed it. Double both limiting sets to preserve all sumset equalities and leave every odd number outside the doubled pair. Retain the pair and adjoin a different odd singleton to each extra copy of the first set. These supersets preserve the intersections of the family and of its h-fold sumsets. A surjection from Q onto ℕ transfers the family and its infinite range to Q.

## References

- Truth anchor: `D5/S3/Arith/Additive/NathansonProblem14InfiniteSpectrum.result`
