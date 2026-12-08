# Angular moments of elastic scattering

## Abstract

Transverse angular scattering can change a cross stress while preserving the lower moments.

**Theorem 1.1 (Quarter-turn cancellation and the reflected cross stress).**

Lean statement: `D5/S3/Geometry/Lorentz/CausalElasticAngularMoments.weighted_moments_and_cross`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/CausalElasticAngularMoments.weighted_moments_and_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At fixed longitudinal velocity, rotate the two transverse coordinates by successive quarter turns. A transverse traceless quadratic changes sign on each quarter turn. The sum of the four quadratic values and the sums weighted by each of the three velocity components vanish. A scalar factor common to the orbit preserves each cancellation.

Reflect one transverse coordinate in the cross-stress sum. The diagonal part of the quadratic cancels. The result is four times the common scalar weight times the off-diagonal coefficient times the squares of both transverse coordinates.

The elastic-scattering replay uses this orbit in each spatial Fourier direction. The transport weight depends only on the longitudinal velocity. The projection identifies the surviving cross component in the retarded response. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1940

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/CausalElasticAngularMoments.weighted_moments_and_cross`
