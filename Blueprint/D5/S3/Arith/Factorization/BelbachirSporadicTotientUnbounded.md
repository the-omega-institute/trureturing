# Belbachir, Ranjan and Singh Question 9.1

## Abstract

For every positive integer alpha the sporadic cardinalities are unbounded along positive multiples of alpha.

**Definition 1.1 (The paper’s prime totient sum).**

$$\forall n \in \mathbb{N},\; \operatorname{supportSumInt}\left(n\right) = \sum_{p \in \operatorname{primeFactors}\left(n\right)} (\operatorname{phi}\left(p\right): \mathbb{Z})$$

*Formalization.* `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.supportSumInt` (`✓ std3`).

*Citation.* Hacène Belbachir, Ravi Ranjan and Shubh N. Singh (2026). *Infinite families and sporadic solutions of the equation φ(n) = c + α ∑_{p|n} φ(p)*. URL: <https://arxiv.org/pdf/2610.36260v1>.

*Commentary.*

Equation (4) sums the integer casts of the totients of distinct prime divisors. The equality with the natural sum of p-1 follows from the prime totient formula.

**Definition 1.2 (Matched moduli).**

$$\forall c \in \mathbb{Z},\; \forall alpha \in \mathbb{Z},\; \forall m \in \mathbb{N},\; (\operatorname{MatchedModulus}\left(c, alpha, m\right)) \Leftrightarrow ((2 \le m) \land (((\operatorname{phi}\left(m\right): \mathbb{Z}) = alpha) \land (c = (0 - alpha) \cdot \operatorname{supportSumInt}\left(m\right))))$$

*Formalization.* `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.MatchedModulus` (`✓ std3`).

*Citation.* Hacène Belbachir, Ravi Ranjan and Shubh N. Singh (2026). *Infinite families and sporadic solutions of the equation φ(n) = c + α ∑_{p|n} φ(p)*. URL: <https://arxiv.org/pdf/2610.36260v1>.

*Commentary.*

Theorem 4.2 specifies a modulus m at least 2, with phi(m)=alpha and c=-alpha times the prime totient sum of m.

**Definition 1.3 (The sporadic set).**

$$\forall c \in \mathbb{Z},\; \forall alpha \in \mathbb{Z},\; \forall n \in \mathbb{N},\; (n \in \operatorname{F}\left(c, alpha\right)) \Leftrightarrow ((4 \le n) \land ((\neg (\operatorname{Prime}\left(n\right))) \land (((\operatorname{phi}\left(n\right): \mathbb{Z}) = c + alpha \cdot \operatorname{supportSumInt}\left(n\right)) \land (\neg (\exists m \in \mathbb{N},\; \exists p \in \mathbb{N},\; (\operatorname{MatchedModulus}\left(c, alpha, m\right)) \land ((\operatorname{Prime}\left(p\right)) \land ((\neg (p \mid m)) \land (n = m \cdot p))))))))$$

*Formalization.* `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.F` (`✓ std3`).

*Citation.* Hacène Belbachir, Ravi Ranjan and Shubh N. Singh (2026). *Infinite families and sporadic solutions of the equation φ(n) = c + α ∑_{p|n} φ(p)*. URL: <https://arxiv.org/pdf/2610.36260v1>.

*Commentary.*

Theorem 4.4 excludes every composite solution of the form m times p with m a matched modulus, p prime and p not dividing m. Here n at least 4 and nonprime is precisely the composite condition.

**Theorem 1.4 (Unbounded sporadic cardinalities at fixed alpha and gcd).**

$$\forall alpha \in \mathbb{Z},\; (0 < alpha) \Rightarrow (\forall K \in \mathbb{N},\; \exists c \in \mathbb{Z},\; (0 < c) \land ((alpha \mid c) \land (((\operatorname{gcd}\left(c, alpha\right): \mathbb{Z}) = alpha) \land (\exists W \in \operatorname{Finset}\left(\mathbb{N}\right),\; (K \le \operatorname{card}\left(W\right)) \land (\forall n \in \mathbb{N},\; (n \in W) \Rightarrow (n \in \operatorname{F}\left(c, alpha\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.result` (`✓ std3`). ∎

*Resolves.* `Problems/belbachir-ranjan-singh-question-91` (proved) by `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"belbachir-ranjan-singh-question-91","declaration_gid":"D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hacène Belbachir, Ravi Ranjan and Shubh N. Singh (2026). *Infinite families and sporadic solutions of the equation φ(n) = c + α ∑_{p|n} φ(p)*. URL: <https://arxiv.org/pdf/2610.36260v1>.

*Commentary.*

Fix a positive integer alpha and a natural bound K. Choose an exponent j with at least 3j primes in its dyadic interval and j-1 at least max(alpha,K,3). Since t<2^t for natural t, the lower endpoint m=2^(j-1) is at least 3 and alpha, and X=2^j is at least K. Use the base B=alpha X^2, whose prime factors are at most m. The subset construction gives a common totient V at least B and, since X^2 K<=X^3<=2^card(R), a finite fiber of at least K integers with common support sum s<X^2. Set c=V-alpha s. This is positive and divisible by alpha. Every member solves equation (4) and no positive c is matched. The fixed gcd equals alpha. Hence the first question has a negative answer for every alpha and no finite upper bound can depend only on the gcd and the divisor structure of alpha. The theorem applies also to K=0. Exact multiplicity and missing-value density in Question 9.2 remain open in this argument.

## References

- Truth anchor: `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.F`
- Truth anchor: `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.MatchedModulus`
- Truth anchor: `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.result`
- Truth anchor: `D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.supportSumInt`
- Dependency: [D5/S3/Arith/Density/DyadicPrimeAbundance](../Density/DyadicPrimeAbundance.md)
- Dependency: [D5/S3/Arith/Factorization/TotientSupportSumFibers](TotientSupportSumFibers.md)
