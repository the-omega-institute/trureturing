# Recovering a primitive spacing from the first detected order

## Abstract

How can a folded prime signal reveal its harmonic spacing when its fundamental can vanish?

An ideal single-prime resonance has a prime p, a positive numerator exponent A and a positive harmonic spacing q, with A and q coprime. Integer orders outside the multiples of q carry zero coefficient. At jq the reading is log(p) times the j-th power of the radius times cos(jθ), where the squared radius is the reciprocal of p to the power A and θ is the phase relative to the chosen instrument origin.

**Theorem 1.1 (The first nonzero order and three aligned readings identify the resonance).**

$$spacingLaw(offset, read(offset))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/PrimitivePrimeHarmonicSpacing.primitive_prime_harmonic_spacing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with the earliest positive order k at which the coefficient is nonzero. Retain k and the readings at k, 2k and 3k. Two primitive resonances have equal records exactly when their primes, numerator exponents, spacings and relative phase cosines agree. The three ordinates equal the signal coefficients at those exact orders. Every order with nonzero coefficient is a multiple of k. A first detection can be certified by inspecting earlier coefficients or by inferring their zeros. For example, if order six is detected, the only earlier candidates for k are one, two and three. Certifying those three zeros establishes k=6.

If the fundamental cosine is nonzero, k equals q. If it vanishes, the second cosine equals minus one, so k equals 2q. In that case the aligned coefficients have the same prime, doubled exponent and doubled phase. The three-order inverse gives the effective prime and exponent. The greatest common divisor of the effective exponent and k is one in the ordinary case and two in the doubled case. Dividing by that common divisor recovers the primitive exponent and spacing. The doubled case also records that the original cosine was zero.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/PrimitivePrimeHarmonicSpacing.primitive_prime_harmonic_spacing`
- Dependency: [D5/S3/Observer/Conditioning/PrimeTripleHarmonicIdentification](PrimeTripleHarmonicIdentification.md)
