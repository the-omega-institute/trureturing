# Recovering a damped harmonic signal from a triangular shutter

## Abstract

Which signal parameters survive the unknown angular alignment of a folded circle reading?

A triangular shutter reports twice the circle distance to a chosen origin. A cosine probe of integral order n applied to this report gives exactly the ordinary order-n circle cosine relative to that origin. The fold preserves an even angular reading at every installation angle. The origin on the unit circle is measured in turns, and the angular offset in the harmonic signal is measured in radians.

**Theorem 1.1 (The second recurrence reading).**

$$m(B,x,R,2) = B(2x^{2}-R)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse.m_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Starting the recurrence with 1 and x gives second coefficient 2x²−R. Multiplication by the same gain B gives the signed second-order observation.

**Theorem 1.2 (The recurrence at all harmonic orders).**

$$m(B,r\,\operatorname{cos}\theta,r^{2},n) = Br^{n}\,\operatorname{cos}(n\theta)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse.m_eq_harmonic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With signed projection x = r cos θ and squared radius R = r², the cosine addition formula identifies the recurrence at every natural order n. Substituting the source phase relative to the instrument offset supplies the recurrence used by the prime-resonance inverse.

**Theorem 1.3 (Four harmonic orders determine the effective coordinates).**

$$harmonicLaw(offset, harmonic(offset))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse.folded_prime_harmonic_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the relative phase as θ, the nonzero real radial scale as r and the nonzero signed common gain as B. The order-n signal is B times r to the power n times cos(nθ). With gain removed, twice the square of the first coefficient minus the second coefficient equals r². With gain unknown, the readings of orders one through four determine the gain, the signed projection r cos θ and the squared radius. Thus the absolute radial scale is determined. A negative radial scale is equivalent to a positive one with the relative phase shifted by half a turn.

Setting x equal to the signed projection and R equal to the squared radius gives a second-order recurrence with coefficients 2x and −R. The determinant for solving the two recurrence equations equals −B²R(R−x²). At a nonzero determinant they recover both coefficients. At an axial phase the sequence is geometric and two successive nonzero terms give their ratio. A positive R keeps the second reading nonzero when the first vanishes.

At zero gain all the positive orders vanish for every radial scale. At zero radial scale they vanish for every gain. The recurrence can have the same first three readings at different gains and radii inside the damped regime. Take zero projection, gain one and squared radius one quarter, or zero projection, gain two and squared radius one eighth. Both triples give zero, minus one quarter and zero. In a prime resonance application the gain and radius satisfy additional arithmetic relations. The analytic zero-sampling limit supplying such a signal comes from a separate theorem.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse.folded_prime_harmonic_inverse`
- Truth anchor: `D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse.m_eq_harmonic`
- Truth anchor: `D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse.m_two`
- Dependency: [D5/S3/Observer/Conditioning/TriangleShutterRigidity](TriangleShutterRigidity.md)
