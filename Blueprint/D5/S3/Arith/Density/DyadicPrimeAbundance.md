# Dyadic prime abundance

## Abstract

Arbitrarily large dyadic intervals contain at least three times their exponent many primes.

**Definition 1.1 (Primes in a dyadic interval).**

$$\forall j \in \mathbb{N},\; \operatorname{dyadicPrimes}\left(j\right) = \operatorname{primesLE}\left(2^{j}\right) \setminus \operatorname{primesLE}\left(2^{(j - 1)}\right)$$

*Formalization.* `D5/S3/Arith/Density/DyadicPrimeAbundance.dyadicPrimes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite set is the difference of the primes at most the two endpoints. Natural subtraction in the exponent gives the empty interval at j=0.

**Theorem 1.2 (Arbitrarily large exponents with many primes).**

$$\forall N \in \mathbb{N},\; \exists j \in \mathbb{N},\; (N \le j) \land ((1 \le j) \land (3 \cdot j \le \operatorname{card}\left(\operatorname{dyadicPrimes}\left(j\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Density/DyadicPrimeAbundance.exists_large_dyadicPrimes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all exponents beyond a threshold had fewer than 3j primes, telescoping the consecutive prime counts would bound the prime counting function at 2^j by a quadratic in j. Chebyshev.pi_ge gives 2^j at most j times that prime count plus j+1 for j at least one. A cubic polynomial is eventually smaller than 2^j, giving a contradiction.

## References

- Truth anchor: `D5/S3/Arith/Density/DyadicPrimeAbundance.dyadicPrimes`
- Truth anchor: `D5/S3/Arith/Density/DyadicPrimeAbundance.exists_large_dyadicPrimes`
