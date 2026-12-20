# Totient quotients of squares

## Abstract

Every positive rational is the quotient of a cubed totient of a square and a fifth-powered totient of a square.

**Theorem 1.1 (Representation with nested prime support).**

Lean statement: `D5/S3/Arith/Factorization/ZhangTotientQuotient.representWithNestedSupport`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Factorization/ZhangTotientQuotient.representWithNestedSupport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Weilin Zhang, Fengyuan Chen, Hongjian Li, Pingzhi Yuan (2025). *On the representation of rational numbers via Euler’s totient function*. DOI: [10.48550/arXiv.2502.18252](https://doi.org/10.48550/arXiv.2502.18252). URL: <https://arxiv.org/pdf/2502.18252v1#page=14>.

*Commentary.*

For a positive rational q, descending through the primes determines the exclusive numerator support from the parity of the signed valuations. A prime contributes its own valuation and can affect only smaller primes through its predecessor.

For each exclusive prime, the Chinese remainder theorem supplies a reduced class whose predecessor valuations give the corresponding unit vector modulo three. The dyadic progression theorem supplies two primes in each of these classes at a common cutoff. Every prime dividing a selected predecessor is below the cutoff, so the common support is closed together with the exclusive support.

The residual exponent at an exclusive prime is an odd multiple of three and at least three. At a common prime the residual is even, and the positive solutions of the corresponding linear equation supply both witness exponents. Matching the valuations yields the rational equality with every denominator prime also dividing the numerator witness.

**Theorem 1.2 (Zhang–Chen–Li–Yuan Question 3.1).**

Lean statement: `D5/S3/Arith/Factorization/ZhangTotientQuotient.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Factorization/ZhangTotientQuotient.result` (`✓ std3`). ∎

*Resolves.* `Problems/zhang-chen-li-yuan-2025-totient-question-3-1` (proved) by `D5/S3/Arith/Factorization/ZhangTotientQuotient.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"zhang-chen-li-yuan-2025-totient-question-3-1","declaration_gid":"D5/S3/Arith/Factorization/ZhangTotientQuotient.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Weilin Zhang, Fengyuan Chen, Hongjian Li, Pingzhi Yuan (2025). *On the representation of rational numbers via Euler’s totient function*. DOI: [10.48550/arXiv.2502.18252](https://doi.org/10.48550/arXiv.2502.18252). URL: <https://arxiv.org/pdf/2502.18252v1#page=14>.

*Commentary.*

For every rational q greater than zero, there are positive integers m and n such that q equals the cube of Euler's totient of m squared divided by the fifth power of Euler's totient of n squared. The witnesses are supplied by the nested-support theorem.

## References

- Truth anchor: `D5/S3/Arith/Factorization/ZhangTotientQuotient.representWithNestedSupport`
- Truth anchor: `D5/S3/Arith/Factorization/ZhangTotientQuotient.result`
- Dependency: [D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes](../../Weil/PrimeNumberTheorem/DyadicProgressionPrimes.md)
