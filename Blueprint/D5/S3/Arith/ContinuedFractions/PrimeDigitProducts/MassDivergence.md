# Divergence at the reference scale

## Abstract

Divergence at the reference scale

**Theorem 1.1 (Eventual reciprocal-prime bounds).**

$$\operatorname{Eventually}\left(x\in \mathbb{R}\mapsto \frac{\log \log x}{2}\le \operatorname{P}\left(x\right)\le 2\log \log x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence.primeReciprocal_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

P(x) sums 1/p over primes p at most the natural floor of x. The filter is atTop on the reals. The frozen second Mertens estimate supplies the two bounds.

**Theorem 1.2 (The reference-scale mass series diverges).**

$$\forall m\in \mathbb{N}, \neg \operatorname{Summable}\left(j\mapsto \operatorname{RealMass}\left(\operatorname{E}\left((m+1)\operatorname{A}\left(2j+1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence.actual_gauss_product_mass_divergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

RealMass(E(t)) is the real-valued restricted Lebesgue mass of the first-pair strict exceedance at threshold t. A is the positive reference scale.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence.actual_gauss_product_mass_divergence`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence.primeReciprocal_bounds`
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Digits](Digits.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions](Excursions.md)
- Dependency: [D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass](PrimeMass.md)
