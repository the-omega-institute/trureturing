# Primes in dyadic progression intervals

## Abstract

Each fixed reduced residue class contains two primes in every sufficiently large open dyadic interval.

**Theorem 1.1 (Two primes in a fixed reduced class).**

Lean statement: `D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes.eventually_two_primes_modEq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes.eventually_two_primes_modEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a positive modulus M and a residue a coprime to M. For every sufficiently large natural cutoff L, there are distinct primes p and q strictly between L and twice L, both congruent to a modulo M.

The pole-subtracted residue-class Dirichlet series is continuous on the boundary. A compact-frequency Fourier minorant localizes the weighted Mangoldt sum to the open dyadic interval on the logarithmic scale. Its positive integral gives a positive limiting pole contribution, and Riemann–Lebesgue removes the boundary error. The nonprime prime-power tail tends to zero, and the maximum weight of one prime tends to zero.

## References

- Truth anchor: `D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes.eventually_two_primes_modEq`
