# Coverage in Quet’s divisor-count sequence

## Abstract

Every positive integer occurs exactly once in Quet’s sequence of greedy multiples.

**Definition 1.1 (An eligible multiple).**

Lean statement: `D5/S3/Arith/Divisors/QuetCoverage.candidate`

*Formalization.* `D5/S3/Arith/Divisors/QuetCoverage.candidate` (`✓ std3`).

*Citation.* Leroy Quet (2007). *OEIS A128556, least unused multiples of the preceding divisor count*. URL: <https://oeis.org/A128556>.

*Commentary.*

The next term must be a positive multiple of the number of positive divisors of the current term. It must differ from every term up to and including the current position.

**Definition 1.2 (Greedy selection).**

Lean statement: `D5/S3/Arith/Divisors/QuetCoverage.seq`

*Formalization.* `D5/S3/Arith/Divisors/QuetCoverage.seq` (`✓ std3`).

*Citation.* Leroy Quet (2007). *OEIS A128556, least unused multiples of the preceding divisor count*. URL: <https://oeis.org/A128556>.

*Commentary.*

Leroy Quet starts at one and always takes the least eligible multiple. The formal sequence stores the prefix in reverse order and uses position zero for the initial one.

**Theorem 1.3 (Every positive integer occurs).**

Lean statement: `D5/S3/Arith/Divisors/QuetCoverage.result`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/QuetCoverage.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a128556-quet-coverage` (proved) by `D5/S3/Arith/Divisors/QuetCoverage.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a128556-quet-coverage","declaration_gid":"D5/S3/Arith/Divisors/QuetCoverage.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Leroy Quet (2007). *OEIS A128556, least unused multiples of the preceding divisor count*. URL: <https://oeis.org/A128556>.

*Commentary.*

A divisor count seen m times forces its first m positive multiples. In a long prefix the divisor bound guarantees one frequent count. Among its multiples, increase each prime exponent to one less than a power of two. Each output divides the square of the input, and all inputs for that output are its divisors. Thus many distinct outputs have counts that are powers of two. A frequent such count forces any sufficiently large prescribed power of two by choosing the prefix length as its tenth power. This forces every sufficiently large prime, then all even numbers, every prime power and finally all multiples of each prime. The exclusion rule prevents repetition.

## References

- Truth anchor: `D5/S3/Arith/Divisors/QuetCoverage.candidate`
- Truth anchor: `D5/S3/Arith/Divisors/QuetCoverage.result`
- Truth anchor: `D5/S3/Arith/Divisors/QuetCoverage.seq`
- Dependency: [D5/S3/Arith/Divisors/DivisorSubpower](DivisorSubpower.md)
