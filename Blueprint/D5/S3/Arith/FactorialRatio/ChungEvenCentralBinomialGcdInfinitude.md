# Infinitely many even central binomial gcd exceptions

## Abstract

Infinitely many even central coprime binomial gcd exceptions lie outside the family 2^s+2.

**Theorem 1.1 (Infinitude of the other even exceptions).**

$$\operatorname{Set.Infinite}\left(\{n : \mathbb{N} \mid (2 \le n) \land (\operatorname{Even}\left(n\right)) \land (\neg(\operatorname{IsPrimePow}\left(n\right))) \land (\forall s \in \mathbb{N},\; \neg(n = 2^{s} + 2)) \land (\forall P \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall e \in \mathbb{N},\; (\operatorname{MaxPrimePower}\left(n, P, p, e\right)) \implies (\neg(\operatorname{Finset.gcd}\left(\operatorname{B1}\left(n, P\right), \operatorname{id}\right) = n \cdot p)))\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result` (`✓ std3`). ∎

*Resolves.* `Problems/chung-2026-central-binomial-gcd-even-infinitude` (proved) by `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chung-2026-central-binomial-gcd-even-infinitude","declaration_gid":"D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

For every cutoff, take an odd t at least five and the first positive j for which three to the power 9j exceeds two to the power t+14j. The ratio at this crossing is less than five quarters. For r=t+14j and a=r-2, the even row n=5*2^a+2 admits a power of three strictly between 2^r and n. Every maximal prime power lies above 2^r and below the next power of two, so its prime base is odd. Binary Lucas congruences force every admissible predecessor coefficient to be even. The binomial multiplicative identity yields divisibility by four throughout the band, while the product np has only one factor of two. Arbitrarily large cutoffs give the asserted infinite set.

## References

- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result`
- Dependency: [D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand](ChungCentralBinomialBand.md)
