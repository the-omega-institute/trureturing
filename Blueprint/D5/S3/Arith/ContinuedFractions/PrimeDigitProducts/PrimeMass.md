# Prime-pair minorants for event masses

## Abstract

Prime-pair minorants for event masses

**Theorem 1.1 (Comparison with a divergent prime-pair minorant).**

$$\forall (\omega: Type*) [\operatorname{MeasurableSpace}\left(\omega\right)] (\mu: \operatorname{Measure}\left(\omega\right)) (E: \mathbb{N}\to \operatorname{Set}\left(\omega\right)) (t: \mathbb{N}\to \mathbb{R}) (C: \mathbb{R}), \operatorname{Tendsto}\left(t, atTop, atTop\right)\land 0\le C\land \operatorname{Eventually}\left(atTop, j\mapsto C\cdot \operatorname{Q}\left(\operatorname{t}\left(j\right)\right)\le \operatorname{RealMass}\left(\mu, \operatorname{E}\left(j\right)\right)\right)\land \neg \operatorname{Summable}\left(j\mapsto C\cdot \operatorname{Lower}\left(\operatorname{t}\left(j\right)\right)\right)\implies \neg \operatorname{Summable}\left(j\mapsto \operatorname{RealMass}\left(\mu, \operatorname{E}\left(j\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass.not_summable_mass_of_prime_pair_cylinders` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

RealMass(μ, A) is μ.real A, the conversion of μ(A) to a real value, which sends infinite measure to zero. The eventual bound uses the atTop filter on natural indices. For real u, Q(u) sums (qp)⁻² over primes q up to the natural floor of √u. For each q, the inner sum uses primes p up to the natural floor of 16(u/q), excluding the primes up to the natural floor of u/q. Lower(u) is log 2 divided by 256u log u, multiplied by the sum of 1/q over the same outer primes. The formulas use Lean’s real square root, logarithm and division and its natural floor.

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
