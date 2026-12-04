# Three readings identify a folded prime resonance

## Abstract

Can three unnormalized readings identify the resonant prime even when the first harmonic vanishes?

Fix a harmonic spacing q and measure the orders q, 2q and 3q at one common installation. The prime resonance family has gain B = log p, squared radius R = 1/pᴬ for a positive integer A, and signed projected coordinate x = √R cos θ. Up to the known common normalization, order j reads B times the j-th power of the radius times cos(jθ). This is the signal supplied by the analytic prime resonance formula.

**Theorem 1.1 (Three orders suffice and two can coincide).**

$$primeLaw(offset, primeRead(offset))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification.prime_triple_harmonic_identification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two such resonances give identical first three orders exactly when they have the same prime, exponent and cosine of the relative phase. For primes two and three, each with exponent two, there are distinct installations with equal first two readings. The statement allows every common instrument offset.

For a nonzero first reading u, write v for the second reading and t for the reciprocal gain. The third is −2u³t² + 3uvt. The bound x² ≤ R implies v ≤ u²t, which leaves at most one admissible positive root. At u = 0 the second reading is −log p divided by pᴬ. Equality of its values for two primes leads to an equality of positive integer prime powers after taking logarithms in reverse. Unique prime factorization recovers the prime; the radius then fixes the exponent.

For the two-order example, the ratio log 3 divided by log 2 lies between three halves and two, as follows from eight being less than nine and three being less than four. The two second-order parabolas over their common first coefficient intersect inside both allowed cosine intervals. Choosing the corresponding two arccosines realizes the collision at actual angles.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification.prime_triple_harmonic_identification`
- Dependency: [D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse](FoldedPrimeHarmonicInverse.md)
