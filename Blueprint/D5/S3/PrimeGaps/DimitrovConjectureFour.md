# Dimitrov's prime-counting Hölder conjecture

## Abstract

Every sufficiently high square-index window of the stated size contains a counterexample to Dimitrov's prime-counting Hölder inequality.

**Definition 1.1 (Inclusive prime count at a real cutoff).**

Lean statement: `D5/S3/PrimeGaps/DimitrovConjectureFour.primeCount`

*Formalization.* `D5/S3/PrimeGaps/DimitrovConjectureFour.primeCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stoyan Dimitrov (2024). *Inequalities involving arithmetic functions*. DOI: [10.1007/s10986-024-09655-x](https://doi.org/10.1007/s10986-024-09655-x). URL: <https://arxiv.org/pdf/2404.17165v1#page=14>.

*Commentary.*

The function counts primes at most the real cutoff by applying the natural prime count to its natural floor.

**Definition 1.2 (Conjecture 4).**

Lean statement: `D5/S3/PrimeGaps/DimitrovConjectureFour.claim`

*Formalization.* `D5/S3/PrimeGaps/DimitrovConjectureFour.claim` (`✓ std3`).

*Citation.* Stoyan Dimitrov (2024). *Inequalities involving arithmetic functions*. DOI: [10.1007/s10986-024-09655-x](https://doi.org/10.1007/s10986-024-09655-x). URL: <https://arxiv.org/pdf/2404.17165v1#page=14>.

*Commentary.*

For every real pair p, q greater than one with reciprocal sum one, the claim asks for a natural threshold. The threshold may depend on the pair. At all real inputs x and y at least that threshold, the prime count at their product is bounded above by the product of the counts at x to the power p and y to the power q, raised to their respective reciprocal exponents.

**Theorem 1.3 (Counterexamples above every threshold at p = q = 2).**

Lean statement: `D5/S3/PrimeGaps/DimitrovConjectureFour.result`

*Proof.* Machine-checked in Lean as `D5/S3/PrimeGaps/DimitrovConjectureFour.result` (`✓ std3`). ∎

*Resolves.* `Problems/dimitrov-2404-17165-conjecture-4` (refuted) by `D5/S3/PrimeGaps/DimitrovConjectureFour.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dimitrov-2404-17165-conjecture-4","declaration_gid":"D5/S3/PrimeGaps/DimitrovConjectureFour.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Stoyan Dimitrov (2024). *Inequalities involving arithmetic functions*. DOI: [10.1007/s10986-024-09655-x](https://doi.org/10.1007/s10986-024-09655-x). URL: <https://arxiv.org/pdf/2404.17165v1#page=14>.

*Commentary.*

For every natural N at least two, there is a square index n strictly between N and 16N where the squared count at n² − 1 exceeds the product of the counts at (n − 1)² and (n + 1)².

Bertrand's postulate gives a strict increase between two square cutoffs. If every center in the window obeyed the proposed inequality, the integer increments after that first increase would grow by at least one per step. The same local inequalities order consecutive ratios, giving a midpoint upper bound that contradicts this quadratic growth.

At a proposed threshold T choose N as the maximum of 2 and T. Take the inputs n − 1 and n + 1. Their product is n² − 1, and taking square roots gives the strict reverse inequality at p = q = 2. These natural witnesses also settle the integer-input reading of the source.

## References

- Truth anchor: `D5/S3/PrimeGaps/DimitrovConjectureFour.claim`
- Truth anchor: `D5/S3/PrimeGaps/DimitrovConjectureFour.primeCount`
- Truth anchor: `D5/S3/PrimeGaps/DimitrovConjectureFour.result`
