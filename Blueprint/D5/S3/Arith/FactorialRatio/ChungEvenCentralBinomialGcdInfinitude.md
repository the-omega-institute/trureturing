# Infinitely many even central binomial gcd exceptions

## Abstract

Infinitely many even central coprime binomial gcd exceptions lie outside the family 2^s+2.

**Definition 1.1 (Largest prime power).**

$$\forall n \in \mathbb{N},\; \forall P \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall e \in \mathbb{N},\; (\operatorname{MaxPrimePower}\left(n, P, p, e\right)) \iff ((\operatorname{Nat.Prime}\left(p\right)) \land (0 < e) \land (P = p^{e}) \land (P \le n) \land (\forall q \in \mathbb{N},\; \forall f \in \mathbb{N},\; (\operatorname{Nat.Prime}\left(q\right)) \implies ((0 < f) \implies ((q^{f} \le n) \implies (q^{f} \le P)))))$$

*Formalization.* `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.MaxPrimePower` (`✓ std3`).

*Citation.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

On page 2, Chung writes P = p^e for the largest prime power at most n, with p prime and e positive. The formal predicate uses natural numbers. Since P is at most n, natural subtraction n-P gives Chung's lower endpoint b(n).

**Definition 1.2 (Central coprime binomial coefficients).**

$$\forall n \in \mathbb{N},\; \forall P \in \mathbb{N},\; \operatorname{B1}\left(n, P\right) = \{\operatorname{Nat.choose}\left(n, k\right) \mid k \in \operatorname{Finset.range}\left(n + 1\right), (n - P < k) \land (k < P) \land (\operatorname{Nat.Coprime}\left(n, k\right))\}$$

*Formalization.* `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.B1` (`✓ std3`).

*Citation.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

On pages 2–3, Chung defines B1 using the strict band n-P < k < P and gcd(n,k) = 1. For P at most n, the formal set uses natural subtraction and takes the image under Nat.choose n of the indices from zero through n satisfying the strict band and Nat.Coprime n k. The gcd of the empty set is zero, as in the paper.

**Theorem 1.3 (Membership in the central band).**

$$\forall n \in \mathbb{N},\; \forall P \in \mathbb{N},\; \forall a \in \mathbb{N},\; (P \le n) \implies ((a \in \operatorname{B1}\left(n, P\right)) \iff (\exists k \in \mathbb{N},\; (n - P < k) \land (k < P) \land (\operatorname{Nat.Coprime}\left(n, k\right)) \land (\operatorname{Nat.choose}\left(n, k\right) = a)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.mem_B1_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

When P is at most n, a member of the finite image has exactly the indicated index description. The inequalities already imply the index lies in the natural range.

**Theorem 1.4 (Existence of a maximal prime power).**

$$\forall n \in \mathbb{N},\; (2 \le n) \implies (\exists P \in \mathbb{N},\; \exists p \in \mathbb{N},\; \exists e \in \mathbb{N},\; \operatorname{MaxPrimePower}\left(n, P, p, e\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.max_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

The finite set of prime powers at most n contains two. Its maximum supplies P and a prime base with positive exponent.

**Theorem 1.5 (Infinitude of the other even exceptions).**

$$\operatorname{Set.Infinite}\left(\{n : \mathbb{N} \mid (2 \le n) \land (\operatorname{Even}\left(n\right)) \land (\neg(\operatorname{IsPrimePow}\left(n\right))) \land (\forall s \in \mathbb{N},\; \neg(n = 2^{s} + 2)) \land (\forall P \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall e \in \mathbb{N},\; (\operatorname{MaxPrimePower}\left(n, P, p, e\right)) \implies (\neg(\operatorname{Finset.gcd}\left(\operatorname{B1}\left(n, P\right), \operatorname{id}\right) = n \cdot p)))\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result` (`✓ std3`). ∎

*Resolves.* `Problems/chung-2026-central-binomial-gcd-even-infinitude` (proved) by `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chung-2026-central-binomial-gcd-even-infinitude","declaration_gid":"D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Chan-Liang Chung (2026). *On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*. DOI: [10.48550/arXiv.2612.11603](https://doi.org/10.48550/arXiv.2612.11603). URL: <https://arxiv.org/abs/2612.11603v1>.

*Commentary.*

For every cutoff, take an odd t at least five and the first positive j for which three to the power 9j exceeds two to the power t+14j. The ratio at this crossing is less than five quarters. For r=t+14j and a=r-2, the even row n=5*2^a+2 admits a power of three strictly between 2^r and n. Every maximal prime power lies above 2^r and below the next power of two, so its prime base is odd. Binary Lucas congruences force every admissible predecessor coefficient to be even. The binomial multiplicative identity yields divisibility by four throughout the band, while the product np has only one factor of two. Arbitrarily large cutoffs give the asserted infinite set.

## References

- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.B1`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.MaxPrimePower`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.max_exists`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.mem_B1_iff`
- Truth anchor: `D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.result`
