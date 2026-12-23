# Zhang's Question (B) on polynomial character sums

## Abstract

Infinitely many ordered pairs of integer polynomials have Legendre character-sum difference one at every odd prime.

**Theorem 1.1 (An infinite family with a common difference of one).**

$$\exists c \in \mathbb{Z},\; c = 1 \land \operatorname{Infinite}\left(\{u \in \mathbb{Z}[X] \times \mathbb{Z}[X] \mid \forall p \in \mathbb{N},\; \left(\operatorname{Prime}\left(p\right) \land p \ne 2\right) \Rightarrow \left(\operatorname{FundamentallyDifferent}\left(p, \operatorname{fst}\left(u\right), \operatorname{snd}\left(u\right)\right) \land \operatorname{characterSum}\left(p, \operatorname{fst}\left(u\right)\right) - \operatorname{characterSum}\left(p, \operatorname{snd}\left(u\right)\right) = c\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.result` (`✓ std3`). ∎

*Resolves.* `Problems/zhang-character-sum-difference-question-b` (proved) by `D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"zhang-character-sum-difference-question-b","declaration_gid":"D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Wenpeng Zhang (2025). *Some interesting number theory problems*. DOI: [10.48550/arXiv.2506.17235](https://doi.org/10.48550/arXiv.2506.17235). URL: <https://arxiv.org/abs/2506.17235v1>.

*Commentary.*

Zhang's Question (B), equation (2) on printed page 3, asks for infinitely many pairs of fundamentally different integer-coefficient polynomials with a fixed difference between their Legendre character sums. The preceding corollary supplies the odd-prime quantifier. The same integer c works for every pair in the set and every odd prime.

The pair u has first and second components fst(u) and snd(u). The frozen characterSum uses the integers 1 through p−1. FundamentallyDifferent requires unequal Legendre symbols at some input in that interval for each odd prime p. The prime proof supplies the instance used by both definitions.

For each natural r use X² and (X−2ʳ)². At an odd prime p the shift 2ʳ is nonzero modulo p. The first symbol is one throughout the interval. The second is zero at the unique representative of 2ʳ and one at every other input. That representative witnesses fundamental difference and contributes the entire sum difference. If the pairs for r and s are equal, evaluating the second polynomials at 2ʳ gives (2ʳ−2ˢ)²=0. Strict increase of powers of two gives r=s, so the pairs form an infinite set.

## References

- Truth anchor: `D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.result`
- Dependency: [D5/S3/ArithSums/ZhangCharacterSumDifferenceRefutation](ZhangCharacterSumDifferenceRefutation.md)
