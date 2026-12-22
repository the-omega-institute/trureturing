# Finite sum intersection spectra over the nonnegative integers

## Abstract

Every finite set of positive integers containing one is a sum intersection spectrum over the nonnegative integers for every infinite index set.

**Theorem 1.1 (Every finite positive spectrum containing one is realized).**

$$\forall (X : \operatorname{Set}\left(\mathbb{N}\right)) (hX : \operatorname{Set}.\operatorname{Finite}\left(X\right)) (hzero : \neg (0 \in X)) (hone : 1 \in X) (Q : \operatorname{Type} u) [\operatorname{Infinite}\left(Q\right)], \exists (A : Q \to \operatorname{Set}\left(\mathbb{N}\right)), \operatorname{Set}.\operatorname{Infinite}\left((\operatorname{Set}.\operatorname{range}\left(A\right))\right) \land X = \{h : \mathbb{N} \mid 0 < h \land \operatorname{fold}\left(h, (\operatorname{Set}.\operatorname{iInter}\left((\operatorname{fun} (q : Q) \mapsto A\left(q\right))\right))\right) = \operatorname{Set}.\operatorname{iInter}\left((\operatorname{fun} (q : Q) \mapsto \operatorname{fold}\left(h, (A\left(q\right))\right))\right)\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result` (`✓ std3`). ∎

*Resolves.* `Problems/nathanson-2026-problem13-finite-spectrum` (proved) by `D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nathanson-2026-problem13-finite-spectrum","declaration_gid":"D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Melvyn B. Nathanson (2026). *Problems and results on intersections of product sets and sumsets in semigroups*. DOI: [10.48550/arXiv.2604.04781](https://doi.org/10.48550/arXiv.2604.04781). URL: <https://arxiv.org/abs/2604.04781v3>.

*Commentary.*

Nathanson asks in arXiv:2604.04781v3, p. 13, “With respect to the additive abelian semigroup ℕ₀, is there a finite set X of positive integers with 1 ∈ X such that X ∉ H_Q(ℕ₀)?” The answer is no for every infinite Q. For each finite X ⊆ ℕ with 0 ∉ X and 1 ∈ X, the theorem constructs a family A with infinite range and spectrum X. The spectrum consists of the positive h with fold h (⋂ q, A q) = ⋂ q, fold h (A q). The fold uses tuples indexed by Fin h, giving exactly h summands with repetitions allowed.

Choose an upper bound H for X. For each excluded d between 2 and H, put t = d(d + 1) and L = t + 1. Start with the common digit set {0, d} ∪ [L, 2L] and add d + 1 and t on the respective sides. The value t is a defect at order d and belongs to the common sumset from order d + 1 onward. Below t, divisibility by d forces common sums to use only 0 and d. Above t, the common interval and zero padding cover all possible sums.

Successive radix packings combine the digit tests. Each base exceeds every low-coordinate sum of order at most H, so decoding preserves the componentwise intersection equalities at those orders. The least significant pair {0, 1} and {0, H + 1} preserves those equalities. For every h > H, the value H + 1 belongs to both h-fold sums by zero padding, while all h-fold sums from the common intersection are divisible by the least significant base.

Keep the encoded pair and add infinitely many distinct supersets of its first member by adjoining distinct singletons outside that member. This preserves the common intersection and the intersections of all folded sets. An embedding of ℕ into Q gives a surjection from Q onto ℕ, which transfers the family and its infinite range to the prescribed index type.

## References

- Truth anchor: `D5/S3/Arith/Additive/NathansonProblem13FiniteSpectrum.result`
