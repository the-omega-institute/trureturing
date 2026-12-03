# Testing a right half-turn against the clean chart

## Abstract

Can a specified wrong half-turn reproduce a clean fit to three marginals?

A right half-turn permutes the eight native Hurwitz rotations. Take the bitwise differences between the addresses of two exposures and order the axes cyclically, starting with the fixed axis. In this order the fixed bit stays put. Each of the other bits becomes the exclusive-or of the fixed bit with the opposite bit.

**Theorem 1.1 (The nuisance second moment disappears from the orientation statistic).**

$$mountLaw(e, mountRead(e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PrimeFlipMountIdentification.prime_flip_mount_identification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the dwell time x, use the product of three Bernoulli weights with parameters r_i x, r_j x and r_k x. For a probability interpretation the mixing law is a probability measure and the parameters lie in the unit interval almost surely. The algebraic identities require integrable first and second moments. They also allow continuous mixing laws. The three one-bit marginals use only those two moments. The triple-flip mass in the original product model also involves the third moment. The first clean marginal is r_i times the mean. A turned exclusive-or marginal equals the sum of its two single-bit rates times the mean, less twice their product times the second moment.

Write the observed marginals as u_i, u_j and u_k. The contrast r_i r_j u_j − r_i r_k u_k − (r_j² − r_k²)u_i vanishes for every clean candidate mean. On the turned chart it equals r_i(r_j − r_k)(r_i − r_j − r_k) times the true mean. At rates log(p)/π, log(q)/π and log(t)/π with all three labels prime and q different from t, the coefficient is nonzero. Every nonzero true mean on this specified turn therefore excludes every proposed clean mean. Different wrong turns can give the same three marginals when each has its own dwell law. For instance, on the first and second axes at primes 5, 7, 11, put all mass at π divided by twice the logarithm of the corresponding fixed prime. The three marginals are one half in both experiments. For two equal-mass mask laws with the corresponding marginals, their total variation times the sum of the absolute contrast coefficients bounds the absolute signal. The fixed-duration product assumption is part of the instrument model.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PrimeFlipMountIdentification.prime_flip_mount_identification`
- Dependency: [D5/S3/Analytic/Probability/BernoulliTriangularLimits](../../Analytic/Probability/BernoulliTriangularLimits.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzAxisCovariance](HurwitzAxisCovariance.md)
- Dependency: [D5/S3/TotalVariation/Metric](../../TotalVariation/Metric.md)
