# Prime-pair minorants for event masses

## Abstract

Prime-pair minorants for event masses

**Theorem 1.1 (Comparison with a divergent prime-pair minorant).**

$$\operatorname{TendsUp}\left(t\right)\land 0\le c\land \operatorname{Eventually}\left(j\mapsto c\cdot \operatorname{Q}\left(\operatorname{t}\left(j\right)\right)\le \operatorname{Mass}\left(j\right)\right)\land \neg \operatorname{Summable}\left(j\mapsto c\cdot \operatorname{Lower}\left(\operatorname{t}\left(j\right)\right)\right)\implies \neg \operatorname{Summable}\left(j\mapsto \operatorname{Mass}\left(j\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass.not_summable_mass_of_prime_pair_cylinders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any measurable space, measure and sequence of subsets E(j), Mass(j) is the real-valued measure of E(j). The real sequence t tends to +∞, c is real, and Eventually is atTop on natural indices. Q(u) sums (qp)⁻² over primes q up to the natural floor of √u and primes p in (u/q, 16u/q] for u ≥ 0. Lower(u) is log 2 divided by 256u log u, multiplied by the sum of 1/q over the same outer primes.

**Theorem 1.2 (Lower bound for the actual exceedance set).**

$$\forall t\in \mathbb{R}, 0\le t\implies \frac{1}{8}\cdot \operatorname{Q}\left(t\right)\le \operatorname{RealMass}\left(\operatorname{E}\left(t\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass.firstProductExceedance_prime_pair_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

E(t) consists of the points in (0, 1) whose first adjacent prime-selected product is strictly greater than t. RealMass is real-valued restricted Lebesgue measure. The strict lower endpoint for p ensures qp > t.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass.firstProductExceedance_prime_pair_lower`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass.not_summable_mass_of_prime_pair_cylinders`
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions](Excursions.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/GaussMeasure](GaussMeasure.md)
