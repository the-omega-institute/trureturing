# Ripà–Di Pietro’s squarefree radix inequality

## Abstract

For every composite squarefree radix r > 1 and base a > 1 with r ∤ a, the eventual tetration speed of a is at least the minimum of its prime-factor speeds.

**Definition 1.1 (Exact speed at a positive height).**

Lean statement: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsSpeedAt`

*Formalization.* `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsSpeedAt` (`✓ std3`).

*Citation.* Marco Ripà; Gabriele Di Pietro (2026). *A compact notation for peculiar properties characterizing integer tetration*. DOI: [10.7546/nntdm.2026.32.3.477-496](https://doi.org/10.7546/nntdm.2026.32.3.477-496). URL: <https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf>.

*Commentary.*

At height b ≥ 1, consecutive tetrations agree exactly through radix powers n and n + v for the pairs at heights (b − 1, b) and (b, b + 1). Exactness requires congruence at each indicated power and failure at the next power.

**Definition 1.2 (Eventual constant speed).**

Lean statement: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsConstantSpeed`

*Formalization.* `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsConstantSpeed` (`✓ std3`).

*Citation.* Marco Ripà; Gabriele Di Pietro (2026). *A compact notation for peculiar properties characterizing integer tetration*. DOI: [10.7546/nntdm.2026.32.3.477-496](https://doi.org/10.7546/nntdm.2026.32.3.477-496). URL: <https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf>.

*Commentary.*

A single positive cutoff suffices for every later height to have speed v. Two such tails intersect, so the value is unique.

**Definition 1.3 (The base and its prime divisors).**

Lean statement: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsSourceSpeeds`

*Formalization.* `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsSourceSpeeds` (`✓ std3`).

*Citation.* Marco Ripà; Gabriele Di Pietro (2026). *A compact notation for peculiar properties characterizing integer tetration*. DOI: [10.7546/nntdm.2026.32.3.477-496](https://doi.org/10.7546/nntdm.2026.32.3.477-496). URL: <https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf>.

*Commentary.*

The base has eventual speed v and each distinct prime divisor p has eventual speed w(p).

**Definition 1.4 (Appendix B, equation (3.4), final branch).**

Lean statement: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.claim`

*Formalization.* `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.claim` (`✓ std3`).

*Citation.* Marco Ripà; Gabriele Di Pietro (2026). *A compact notation for peculiar properties characterizing integer tetration*. DOI: [10.7546/nntdm.2026.32.3.477-496](https://doi.org/10.7546/nntdm.2026.32.3.477-496). URL: <https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf>.

*Commentary.*

For every composite squarefree radix r > 1 and every integer base a > 1 with r ∤ a, the source speeds exist. For every assignment of those speeds, some prime divisor p of a attains the minimum over its distinct prime divisors and has speed at most v. The condition r ∤ a allows common prime divisors.

**Theorem 1.5 (The composite squarefree inequality).**

Lean statement: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.result` (`✓ std3`). ∎

*Resolves.* `Problems/ripa-di-pietro-squarefree-tetration-inequality` (proved) by `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ripa-di-pietro-squarefree-tetration-inequality","declaration_gid":"D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Marco Ripà; Gabriele Di Pietro (2026). *A compact notation for peculiar properties characterizing integer tetration*. DOI: [10.7546/nntdm.2026.32.3.477-496](https://doi.org/10.7546/nntdm.2026.32.3.477-496). URL: <https://nntdm.net/papers/nntdm-32/NNTDM-32-3-477-496.pdf>.

*Commentary.*

Adjacent towers stabilize modulo each positive modulus. Induction on the modulus uses prime powers and, on unit branches, descent to the Euler totient. At an odd radix prime q not dividing a, stabilization modulo q − 1 makes the adjacent tower difference divisible by q − 1. Lifting the exponent then gives a constant local increment. At 2 the towers of an odd base are odd, so their differences are even and the even-exponent formula applies.

At a prime dividing a, the valuation of an adjacent difference grows with the tower and eventually exceeds every fixed affine function of height. The squarefree radix order is the minimum of the prime orders. Among the affine tails for the remaining primes, a smallest slope with a smallest intercept among ties eventually attains the minimum. This supplies the eventual constant speed for a and for each of its prime divisors, since a composite radix cannot divide a prime.

At a unit radix prime attaining the slope for a, every prime divisor of a is also a unit. The local congruence at the smallest prime-factor speed propagates through each prime power in the factorization and their product. The exact power witnesses identify the resulting valuation increments with the source speeds at height b, using adjacent differences starting at b − 1 and b.

## References

- Truth anchor: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsConstantSpeed`
- Truth anchor: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsSourceSpeeds`
- Truth anchor: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.IsSpeedAt`
- Truth anchor: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.claim`
- Truth anchor: `D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality.result`
