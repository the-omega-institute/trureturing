# A counterexample to both versions of Agama's Conjecture 3.1

## Abstract

The first 93 odd primes refute both source versions of Agama's Conjecture 3.1.

**Definition 1.1 (arXiv statement).**

$$claim = (\forall H \in P, \operatorname{Complete}\left(H\right) \lor \operatorname{Prime}\left(L\right) \lor \operatorname{omega}\left(L\right) = 2)$$

*Formalization.* `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The family P consists of sets H of an odd number of successive odd primes starting at 3. Write L for the sum of H. Completeness means that L divides the product of H in the integers. In both arXiv versions, the count ω(L) includes each distinct prime divisor once. [arXiv v1, p. 5](https://arxiv.org/pdf/1802.05124v1#page=5) · [arXiv v2, p. 5](https://arxiv.org/pdf/1802.05124v2#page=5)

**Definition 1.2 (Journal statement).**

$$journalClaim = (\forall H \in P, \operatorname{Complete}\left(H\right) \lor \operatorname{Prime}\left(L\right) \lor \operatorname{Omega}\left(L\right) = 2)$$

*Formalization.* `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.journalClaim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The family P, sum L and integer completeness are as above. The printed index p∥L makes Ω(L) count the primes p that divide L and whose squares do not divide L. [Journal Definition 3.1, p. 818](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=2) · [Journal Conjecture 3.1, p. 822](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=6)

**Definition 1.3 (Disjunction of the source statements).**

$$eitherClaim = (claim \lor journalClaim)$$

*Formalization.* `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.eitherClaim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two trichotomies are versions of the same source conjecture.

**Theorem 1.4 (The first 93 odd primes).**

$$\neg eitherClaim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The odd primes through 491 form a strictly increasing list of length 93. Their sum is 21035 = 5 × 7 × 601. Each of its three prime divisors has exponent one. The product has no factor 601 because every entry is smaller than 601. The sum is composite, both counts are three, and completeness fails.

The earlier 37-prime arXiv witness has sum 2745 = 3² × 5 × 61. It satisfies the journal's third alternative because 5 and 61 each have exponent one. [Earlier witness and source comparison](https://github.com/the-omega-institute/trureturing/issues/37666#issuecomment-7314898029) · [OEIS A071148](https://oeis.org/A071148)

## References

- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.claim`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.eitherClaim`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.journalClaim`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaOddPrimePrefix.result`
