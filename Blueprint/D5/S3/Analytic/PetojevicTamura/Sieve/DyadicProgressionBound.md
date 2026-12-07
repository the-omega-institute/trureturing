# Prime log weight in dyadic progressions

## Abstract

Prime log weight in dyadic progressions.

**Theorem 1.1 (Explicit odd-prime log-weight bound).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.oddPrimeClassWeight_le_dyadic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.oddPrimeClassWeight_le_dyadic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every real x at least 2 and all natural n and r with 2 to the power n at most x to the power 1/3 and r less than 2 to the power n, the log weight of the odd primes at most the natural floor of x in residue r modulo 2 to the power n is at most 222 times x divided by 2 to the power n.

The Selberg weights bound the unweighted odd-prime count. The remainder and the small-prime term fit the same x divided by the modulus scale.

**Theorem 1.2 (One progression constant for all dyadic classes).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.dyadicProgressionPrimeWeightBound`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.dyadicProgressionPrimeWeightBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

One nonnegative real C works eventually as real x tends to positive infinity. For every natural n at least 1 with 2 to the power n at most x to the power 1/3 and every residue r less than 2 to the power n, the odd-prime log weight is at most C times x divided by 2 to the power n. Take C = 222.

**Theorem 1.3 (Comparison from a short-interval variance bound).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.uniformComparison_of_selberg`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.uniformComparison_of_selberg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

Given SelbergSumBound, UniformComparison holds. Fix a natural cutoff K and a positive real tolerance ε. There exists a real X at least 2 such that, for every real x at least X and every set G of positive integers, if the symmetric difference of G and the inverse image of G under T is finite and its maximum is at most K, then discrepancy G x is strictly less than ε. The empty defect has maximum zero. For real x and a set G of positive integers, discrepancy G x is the absolute difference between the number of primes in G at most the natural floor of x divided by the total number of primes at most that floor, and the number of positive members of G at most that floor divided by the real x.

The available unconditional dyadic progression bound supplies the other analytic input.

## References

- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.dyadicProgressionPrimeWeightBound`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.oddPrimeClassWeight_le_dyadic`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound.uniformComparison_of_selberg`
