# Recovery of the prime-power slices

## Abstract

Ordinary adjacency spectral injectivity lifts from a loop-inclusive base through a sufficiently large prime or its square.

**Theorem 1.1 (Large-prime lift).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.spectrumInjective_large_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.spectrumInjective_large_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

Let m,t,e be natural with m positive, t prime, m coprime to t^e, e equal to 1 or 2, and m < t − 1. Assume equality of integer Ramanujan spectrum multisets at m implies equality of the two divisor sets whenever both are subsets of all positive divisors of m. Then equality of the ordinary adjacency-root multisets at mt^e implies equality of any two proper-divisor subsets. Multiplicity reduction modulo t − 1 selects the layer whose second frequency is trivial. The maximal eigenvalue determines the degree digits. Each layer digit lies in an integer interval of width m, which makes mixed-radix decoding unique. Its coordinate projections give the base spectra.

**Theorem 1.2 (Base spectrum at 15).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base15`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base15` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For arbitrary finite subsets D and E of all positive divisors of 15, equality of their integer Ramanujan spectrum multisets implies D equals E. The all-divisor domain permits the uniform loop and is the base condition used in slice recovery.

**Theorem 1.3 (Base spectrum at 45).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base45`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base45` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For arbitrary finite subsets D and E of all positive divisors of 45, equality of their integer Ramanujan spectrum multisets implies D equals E. The all-divisor domain permits the uniform loop and is the base condition used in slice recovery.

**Theorem 1.4 (Base spectrum at 75).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base75`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base75` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wasin So (2006). *Integral circulant graphs*. DOI: [10.1016/j.disc.2005.11.006](https://doi.org/10.1016/j.disc.2005.11.006). URL: <https://doi.org/10.1016/j.disc.2005.11.006>.

*Commentary.*

For arbitrary finite subsets D and E of all positive divisors of 75, equality of their integer Ramanujan spectrum multisets implies D equals E. The all-divisor domain permits the uniform loop and is the base condition used in slice recovery.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base15`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base45`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.base75`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PrimePowerLift.spectrumInjective_large_prime`
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/DivisorGrid](DivisorGrid.md)
- Dependency: [D5/S3/Combinatorics/Graph/IntegralCirculant/Spectrum](Spectrum.md)
