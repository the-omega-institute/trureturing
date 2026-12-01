# An odd-prime prefix that refutes Agama's Conjecture 3.1

## Abstract

The first 37 odd primes refute all three alternatives of Agama's Conjecture 3.1.

**Definition 1.1 (The three alternatives).**

$$claim = (\forall H \in P, \operatorname{Complete}\left(H\right) \lor \operatorname{Prime}\left(L\right) \lor \operatorname{omega}\left(L\right) = 2)$$

*Formalization.* `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every odd number of successive odd primes starting at 3, let H be their set and L their sum. The family P consists of all such H. Agama asserts that L divides the product in the integers, or L is prime, or L has exactly two distinct prime divisors. [Agama, Complete sets, arXiv v2, Conjecture 3.1](https://arxiv.org/pdf/1802.05124v2#page=5)

**Theorem 1.2 (The first 37 odd primes).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The odd primes through 163 form a strictly increasing list of length 37. Their sum is 2745 = 3² × 5 × 61, so it is composite and has three distinct prime divisors. The product has residue 3 modulo 9, and the sum is a multiple of 9. Divisibility of the product by the sum would force the product to be divisible by 9. These prefix sums are tabulated in OEIS A071148. [OEIS A071148](https://oeis.org/A071148)

The journal prints a count of primes dividing L to exactly the first power. For 2745 that count is two, from 5 and 61. The statement above uses the distinct-prime count printed in both arXiv versions. [Journal article, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)

## References

- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.claim`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.result`
