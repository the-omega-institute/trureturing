# Symbolic powers in a local cubic Veronese ring

## Abstract

Symbolic and ordinary squares agree but cubes differ in a local Veronese ring.

**Definition 1.1 (Symbolic power).**

$$\forall B \in Type,\; [\operatorname{CommRing}\left(B\right)] \forall J \in \operatorname{Ideal}\left(B\right),\; \forall n \in \mathbb{N},\; \operatorname{symbolicPower}\left(J, n\right) = inf_{q \in \operatorname{minimalPrimes}\left(J\right)} \operatorname{comap}\left(\operatorname{algebraMap}\left(B, \operatorname{AtPrime}\left(q\right)\right), \operatorname{map}\left(\operatorname{algebraMap}\left(B, \operatorname{AtPrime}\left(q\right)\right), J^{n}\right)\right)$$

*Formalization.* `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.symbolicPower` (`✓ std3`).

*Citation.* Marie Amalore Nambi and S Selvaraja (2026). *Symbolic powers of binomial edge ideals via d-sequences*. DOI: [10.48550/arXiv.2612.04627](https://doi.org/10.48550/arXiv.2612.04627). URL: <https://arxiv.org/abs/2612.04627v1>.

*Commentary.*

Intersect the contractions of the extensions of the ordinary power to the local rings at the minimal primes over the ideal.

**Definition 1.2 (Cohen–Macaulay condition).**

$$\forall B \in Type,\; [\operatorname{CommRing}\left(B\right)] \operatorname{CohenMacaulay}\left(B\right) \Leftrightarrow \left(\forall q \in \operatorname{Ideal}\left(B\right),\; \operatorname{IsMaximal}\left(q\right) \Rightarrow \exists rs \in \operatorname{List}\left(\operatorname{AtPrime}\left(q\right)\right),\; \operatorname{IsRegular}\left(\operatorname{AtPrime}\left(q\right), rs\right) \land \operatorname{ringKrullDim}\left(\operatorname{AtPrime}\left(q\right)\right) = \operatorname{length}\left(rs\right)\right)$$

*Formalization.* `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.CohenMacaulay` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Marie Amalore Nambi and S Selvaraja (2026). *Symbolic powers of binomial edge ideals via d-sequences*. DOI: [10.48550/arXiv.2612.04627](https://doi.org/10.48550/arXiv.2612.04627). URL: <https://arxiv.org/abs/2612.04627v1>.

*Commentary.*

In each maximal localization, a regular sequence has length equal to the Krull dimension. The claim imposes Noetherianity on the ring.

**Definition 1.3 (Ordered d-sequence).**

$$\forall B \in Type,\; [\operatorname{CommRing}\left(B\right)] \forall rs \in \operatorname{List}\left(B\right),\; \operatorname{IsDSequence}\left(rs\right) \Leftrightarrow \left(\forall i \in \operatorname{Fin}\left(\operatorname{length}\left(rs\right)\right),\; \neg\left(\operatorname{get}\left(rs, i\right) \in \operatorname{ofList}\left(\operatorname{eraseIdx}\left(rs, \operatorname{val}\left(i\right)\right)\right)\right)\right) \land \left(\forall i \in \operatorname{Fin}\left(\operatorname{length}\left(rs\right)\right),\; \forall j \in \operatorname{Fin}\left(\operatorname{length}\left(rs\right)\right),\; i \leq j \Rightarrow \forall z \in B,\; z \cdot \left(\operatorname{get}\left(rs, i\right) \cdot \operatorname{get}\left(rs, j\right)\right) \in \operatorname{ofList}\left(\operatorname{take}\left(rs, \operatorname{val}\left(i\right)\right)\right) \Leftrightarrow z \cdot \operatorname{get}\left(rs, j\right) \in \operatorname{ofList}\left(\operatorname{take}\left(rs, \operatorname{val}\left(i\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.IsDSequence` (`✓ std3`).

*Citation.* Marie Amalore Nambi and S Selvaraja (2026). *Symbolic powers of binomial edge ideals via d-sequences*. DOI: [10.48550/arXiv.2612.04627](https://doi.org/10.48550/arXiv.2612.04627). URL: <https://arxiv.org/abs/2612.04627v1>.

*Commentary.*

The first clause tests minimal generation by removing the entry in position i. The second compares colon ideals for zero-based indices i and j.

**Definition 1.4 (The propagation question).**

$$claim \Leftrightarrow \left(\forall B \in Type,\; [\operatorname{CommRing}\left(B\right)] [\operatorname{IsNoetherianRing}\left(B\right)] \forall J \in \operatorname{Ideal}\left(B\right),\; \forall rs \in \operatorname{List}\left(B\right),\; \operatorname{CohenMacaulay}\left(B\right) \Rightarrow 2 \leq \operatorname{length}\left(rs\right) \Rightarrow J = \operatorname{ofList}\left(rs\right) \Rightarrow \operatorname{IsRadical}\left(J\right) \Rightarrow \operatorname{IsDSequence}\left(rs\right) \Rightarrow \operatorname{IsRegular}\left(B, \operatorname{take}\left(rs, \operatorname{length}\left(rs\right) - 1\right)\right) \Rightarrow \left(\exists n \in \mathbb{N},\; 2 \leq n \land \operatorname{symbolicPower}\left(J, n\right) = J^{n}\right) \Rightarrow \left(\forall n \in \mathbb{N},\; 1 \leq n \Rightarrow \operatorname{symbolicPower}\left(J, n\right) = J^{n}\right)\right)$$

*Formalization.* `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.claim` (`✓ std3`).

*Citation.* Marie Amalore Nambi and S Selvaraja (2026). *Symbolic powers of binomial edge ideals via d-sequences*. DOI: [10.48550/arXiv.2612.04627](https://doi.org/10.48550/arXiv.2612.04627). URL: <https://arxiv.org/abs/2612.04627v1>.

*Commentary.*

Question 3.10 imposes radicality, a generating d-sequence of length at least two and regularity of the initial segment. It asks whether equality of the two powers at some exponent at least two implies equality at every positive exponent.

**Theorem 1.5 (The local Veronese counterexample).**

$$\neg\left(\forall B \in Type,\; [\operatorname{CommRing}\left(B\right)] [\operatorname{IsNoetherianRing}\left(B\right)] \forall J \in \operatorname{Ideal}\left(B\right),\; \forall rs \in \operatorname{List}\left(B\right),\; \operatorname{CohenMacaulay}\left(B\right) \Rightarrow 2 \leq \operatorname{length}\left(rs\right) \Rightarrow J = \operatorname{ofList}\left(rs\right) \Rightarrow \operatorname{IsRadical}\left(J\right) \Rightarrow \operatorname{IsDSequence}\left(rs\right) \Rightarrow \operatorname{IsRegular}\left(B, \operatorname{take}\left(rs, \operatorname{length}\left(rs\right) - 1\right)\right) \Rightarrow \left(\exists n \in \mathbb{N},\; 2 \leq n \land \operatorname{symbolicPower}\left(J, n\right) = J^{n}\right) \Rightarrow \left(\forall n \in \mathbb{N},\; 1 \leq n \Rightarrow \operatorname{symbolicPower}\left(J, n\right) = J^{n}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.result` (`✓ std3`). ∎

*Resolves.* `Problems/nambi-selvaraja-2026-question-3-10` (refuted) by `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nambi-selvaraja-2026-question-3-10","declaration_gid":"D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marie Amalore Nambi and S Selvaraja (2026). *Symbolic powers of binomial edge ideals via d-sequences*. DOI: [10.48550/arXiv.2612.04627](https://doi.org/10.48550/arXiv.2612.04627). URL: <https://arxiv.org/abs/2612.04627v1>.

*Commentary.*

Set U=u+v and V=u+2v. The degree-zero part of the polynomial ring graded by total degree modulo three is the third Veronese ring. Localize it at the kernel of the constant coefficient. The parameters U³ and V³ form a regular sequence, and their ideal has radical equal to the maximal ideal. For F=UV, the original generators Fu and Fv span the intersection of the two coordinate prime contractions. The principal ideal generated by Fu is radical, which gives the last colon equality. Each generator has a linear factor missing from the other, which proves minimal generation. The symbolic power at exponent n consists of the localized contraction of the ideal (UⁿVⁿ) from the polynomial ring. At n=2 its monomials are divisible by one of U⁴V², U³V³ and U²V⁴ in the Veronese ring. At n=3 the coefficient of U³V³ vanishes on every ordinary cube element before localization. A denominator has nonzero constant coefficient, so multiplying U³V³ by a denominator preserves its nonzero coefficient at that monomial.

## References

- Truth anchor: `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.CohenMacaulay`
- Truth anchor: `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.IsDSequence`
- Truth anchor: `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.claim`
- Truth anchor: `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.result`
- Truth anchor: `D5/S3/Factorization/IdealPowers/NambiSelvarajaSymbolicPowers.symbolicPower`
