# Marques–Trojovský Conjecture 2

## Abstract

The tail thresholds in Marques–Trojovský Conjecture 2 tend to minus one.

**Definition 1.1 (Inclusive prime count).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.primeCount`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.primeCount` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

For real t, π(t) counts primes with real cast at most t. Lean uses the real cast of Nat.primeCounting at the natural floor of t.

**Definition 1.2 (One-based prime index).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.primeAt`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.primeAt` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

For each positive natural j, p(j) is Nat.nth Nat.Prime at j minus one. The one-based sequence starts at p(1) = 2.

**Definition 1.3 (The Bonse exponent).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.k`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.k` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

For a natural n and real x, the exponent is n minus π(n) plus π(n)/π(log n) minus x times π(π(n)). The paper uses natural n at least eight.

**Definition 1.4 (The logarithmic error).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.E`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.E` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

For a natural n and real x, E(n,x) is θ(p(n)) minus k(n,x) times log p(n+1). Here θ(t) sums log p over primes p at most the real cutoff t.

**Definition 1.5 (The positivity threshold).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.alpha`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.alpha` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

Equation (6.2) gives alpha(n) = −E(n,0)/(π(π(n)) log p(n+1)). The slope π(π(n)) log p(n+1) is positive for n at least eight, so this quotient is the infimum of the real x with E(n,x) > 0.

**Definition 1.6 (The supremum over the integer tail).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.A`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.A` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

Equation (6.4) takes the supremum of alpha(n) over every natural n at least m, for m at least eight. This set contains alpha(m), and convergence of alpha gives an upper bound. Its real supremum agrees with the paper's extended-real supremum.

**Definition 1.7 (The logarithmic correction).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.correction`

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.correction` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

For a natural m, the correction is log log m divided by log m. It tends to zero as m tends to infinity.

**Definition 1.8 (The printed Conjecture 2).**

$$claim = (\exists kappa \in Real,\; 0 < kappa \land \left(\exists e \in Nat \to Real,\; \operatorname{IsLittleO}\left(atTop, e, correction\right) \land \operatorname{Eventually}\left(atTop, (m \mapsto \operatorname{A}\left(m\right) = -2 + kappa \cdot \operatorname{correction}\left(m\right) + \operatorname{e}\left(m\right))\right)\right))$$

*Formalization.* `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.claim` (`✓ std3`).

*Citation.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

Section 8, p. 22 of arXiv:2511.13691v1. The eventual equality ranges over natural m tending to infinity and so applies on an eventual subset of m at least eight. The little-o relation compares real sequences on the same filter.

**Theorem 1.9 (The conjecture is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.printedConjecture_refuted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

The frozen classical `D5/S3/Zeros/GRH.riemannHypothesis` supplies the RH parameter in Schoenfeld's bound for ψ at real cutoffs at least 5000. The ψ–θ comparison gives θ(t) − t = o(t/log t). The inclusive Abel identity then gives π(t) = t/log t + t/(log t)^2 + o(t/(log t)^2). Its integral term is t/(log t)^2 + 2t/(log t)^3 + o(t/(log t)^3).

At the exact next prime p(n+1), π(p(n+1)) equals n+1 and θ(p(n+1)) − θ(p(n)) equals log p(n+1). These identities replace θ(p(n)) with (n − T(p(n+1))) log p(n+1), where T is the Abel integral. Write y = log n and z = log y. After multiplication by y²/n and subtraction of z, π(n)/π(log n) tends to −1 and π(n) − T(p(n+1)) tends to zero. The scaled denominator π(π(n)) tends to one. Thus alpha(n) tends to −1.

An eventually uniform upper bound on all alpha(n) for n at least m, together with alpha(m) as a lower bound, gives A(m) tending to −1. Both the printed correction and its little-o remainder tend to zero. The conjecture would give A(m) tending to −2, contrary to uniqueness of real limits.

## References

- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.A`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.E`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.alpha`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.claim`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.correction`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.k`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.primeAt`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.primeCount`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyConjectureTwo.printedConjecture_refuted`
- Truth anchor: `D5/S3/Zeros/GRH.riemannHypothesis`
- Dependency: [D5/S3/Weil/Mertens/Cryptids/Schoenfeld](../../Weil/Mertens/Cryptids/Schoenfeld.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
