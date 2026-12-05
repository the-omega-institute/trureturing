# Native arc clock populations

## Abstract

Determine the native rational clock populations that match the first two retention power sums.

**Theorem 1.1 (The admissible population sizes).**

$$\forall N \in \mathbb{N},\; \operatorname{Population}\left(N\right) \Leftrightarrow 384 \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation.native_clock_population_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Population(N) means there is a list of N rational speeds x. Every entry comes from a reduced aperture p/q with integers 0 ≤ p ≤ q, q > 0, and gcd(p,q) = 1, via x = (q² − p²)/(q² + p²). Each entry satisfies (8x − 4)² ≤ 7. The sums of the speeds and their squares are N/2 and 55N/192, respectively. For positive N these correspond to equal-weight averages of 1/2 and 55/192. At N = 0 the empty list realizes both raw sums.

Every native speed has denominator coprime to 6 after cancellation. For any rational x with such a denominator, (x² − x)/2 also has denominator coprime to 6, since the numerator of the difference is even after clearing the odd denominator. The sum of (x² − x)/2 is −41N/384. Because 41 is coprime to 384, the denominator condition forces 384 to divide N. This direction applies without the support inequality.

At size 384 the apertures 7/9, 3/4, 1/2, 11/23 and 6/17 occur 61, 85, 108, 85 and 45 times. Their speeds are 80/325, 91/325, 195/325, 204/325 and 253/325. They satisfy the support bound and give sums 192 and 110. Concatenating copies realizes every positive multiple of 384. A population of size 64 to any natural power cannot satisfy both moments, since every such size is coprime to 3.

The mathematical source is the Omega Unification formalization request https://github.com/the-omega-institute/trureturing-requests/issues/1535 .

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OctarconNativeClockPopulation.native_clock_population_iff`
