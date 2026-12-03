# Three moments survive the endpoint rotation

## Abstract

Which duration laws give identical two-exposure readings in a three-clock instrument?

Normalize a dwell time to the unit interval and write a, b and c for the effective gains, with duration scale absorbed. Conditional on the duration x the three flips have product Bernoulli weights with parameters ax, bx and cx. For a probability interpretation these parameters belong to the unit interval. Average over an initial address uniform on the eight half-integral Hurwitz units with scalar coordinate +1/2, independent of the flip mask. The two measurements retain all eight mask weights and the frequencies of the identity and three coordinate half-turns of the native relative quaternion.

**Theorem 1.1 (Combined records at nonzero gains, rotation-only readings at full rank, and sharp fourth-moment ambiguity).**

$$quotientLaw(t, pageRead(t))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PrimeClockMomentQuotient.prime_clock_moment_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every mask weight has degree at most three in x. When all gains are nonzero, the one-, two- and three-bit joint flip events recover the first three moments. The relative quaternion is the final unit times the conjugate of the initial unit. A two-bit difference contributes equal shares to the half-turns on its two axes. The native four-frequency linear part has rank three exactly when abc and a+b+c are nonzero and at least two gains differ. Its difference equations determine the second moment, the sum of the half-turn frequencies determines the third, and the identity frequency determines the first.

For two probability laws with the same three moments, subtract the degree-three terms from x to the fourth power using the monic shifted fourth Chebyshev polynomial. Its range is from −1/128 to 1/128. The largest fourth-moment difference is therefore 1/64, or L⁴/64 after multiplying durations by L. Equality forces support on alternating extrema. The three moment equations then fix all the weights. One law puts weights one quarter, one half and one quarter at zero, one half and one. The other puts one half at each of one half minus and plus the square root of two divided by four. Interchanging these two laws gives every other equality case.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeClockMomentQuotient.prime_clock_moment_quotient`
- Dependency: [D5/S3/Analytic/Probability/BernoulliTriangularLimits](../../Analytic/Probability/BernoulliTriangularLimits.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance](HurwitzAxisCovariance.md)
