# The next Bonse positivity threshold term

## Abstract

The Bonse positivity threshold has next coefficient minus one and an unattained eventual tail supremum.

For real t, π(t) counts primes at most t. The primes are indexed from p₁ = 2. For an integer n ≥ 8 and real x, let k(n,x) = n − π(n) + π(n)/π(log n) − x π(π(n)), and let Eₙ(x) = θ(pₙ) − k(n,x) log pₙ₊₁. The positive slope π(π(n)) log pₙ₊₁ gives the threshold αₙ = −Eₙ(0)/(π(π(n)) log pₙ₊₁) in equation (6.2). Equation (6.4) takes Aₘ to be the supremum of these thresholds over every natural n ≥ m.

**Theorem 1.1 (Next coefficient).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold.tendsto_log_log_mul_alpha_add_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold.tendsto_log_log_mul_alpha_add_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

As n tends to infinity through the natural numbers, log log n times (αₙ + 1) tends to −1.

Write y = log n, z = log y, B = n/y², p = pₙ₊₁, u = π(n), q = u/π(y), and r = π(u). The exact identities π(p) = n + 1 and θ(p) − θ(pₙ) = log p give αₙ = (q − (u − T(p)))/r.

The expansion `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.primeCount_three_terms` at y gives z(q/B − z + 1) tending to −1. The Abel estimate `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.T_two_terms_bigO` and the exact next-prime count give z((u − T(p))/B − z) tending to zero. Also z(r/B − 1) tends to zero and r/B tends to one. Substituting these four limits into the exact quotient gives the coefficient.

**Theorem 1.2 (Unattained tail supremum).**

Lean statement: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold.exists_cutoff_strict_and_supremum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold.exists_cutoff_strict_and_supremum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Diego Marques, Pavel Trojovský (2025). *Asymptotic error terms in Bonse-type inequalities*. DOI: [10.48550/arXiv.2511.13691](https://doi.org/10.48550/arXiv.2511.13691). URL: <https://arxiv.org/abs/2511.13691v1>.

*Commentary.*

There exists a natural m₀ ≥ 8 such that for every natural m ≥ m₀, αₘ < −1, Aₘ = −1, and αₙ < Aₘ for every natural n ≥ m. The cutoff is existential.

The coefficient limit and eventual positivity of log log n give eventual strictness. Dividing by log log n also gives αₙ tending to −1. Each sufficiently late tail is nonempty and bounded above by −1. Its values converge to −1, so every upper bound is at least −1. The strict inequality at every index excludes attainment.

## References

- Truth anchor: `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.T_two_terms_bigO`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.primeCount_three_terms`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold.exists_cutoff_strict_and_supremum`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/MarquesTrojovskyBonseThreshold.tendsto_log_log_mul_alpha_add_one`
- Dependency: [D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion](InclusiveAbelExpansion.md)
