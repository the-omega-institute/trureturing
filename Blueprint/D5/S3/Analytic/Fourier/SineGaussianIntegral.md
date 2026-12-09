# Angular sine Gaussian integral

## Abstract

A sharp scalar bound for the angular sine Gaussian integral.

**Definition 1.1 (Integral over the angular interval).**

Lean statement: `D5/S3/Analytic/Fourier/SineGaussianIntegral.angularIntegral`

*Formalization.* `D5/S3/Analytic/Fourier/SineGaussianIntegral.angularIntegral` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For real b, J(b) is the interval integral of exp(-b sin(v)^2) for v from -pi/2 to pi/2.

**Theorem 1.2 (Sharp bound and equality case).**

Lean statement: `D5/S3/Analytic/Fourier/SineGaussianIntegral.angularIntegral_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/SineGaussianIntegral.angularIntegral_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real b >= 0, J(b) <= pi/sqrt(1+b), with equality exactly when b = 0.

Let M_j(b) be the integral of the same weight multiplied by sin(v)^(2j). Differentiation under the interval integral gives J'(b) = -M_1(b). Integrating the derivative in v of sin(v) cos(v) times the weight gives J(b) - 2(1+b) M_1(b) + 2b M_2(b) = 0, because the endpoint values vanish. The derivative of sqrt(1+b) J(b) is then -b M_2(b)/sqrt(1+b). Continuity and positivity at v = pi/6 give M_2(b) > 0. The normalized integral strictly decreases from its value pi at zero.

The earlier Appendix H contour derivation uses J(b) ≤ π√2/√(1+b) at b = s tan(η) ≥ 0 in its finite contour-amplitude bound. https://github.com/the-omega-institute/trureturing-books/issues/9255#issuecomment-7541430656

The subsequent scalar note proves the sharper prefactor π. Lean verifies the sharp real-variable bound for b ≥ 0 and its equality case. https://github.com/the-omega-institute/trureturing-books/issues/9255#issuecomment-7541490788

Bărar, Mocanu and Raşa give a related modified-Bessel bound in Theorem 3.1 of Bounds for some entropies and special functions (arXiv:1801.05003).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/SineGaussianIntegral.angularIntegral`
- Truth anchor: `D5/S3/Analytic/Fourier/SineGaussianIntegral.angularIntegral_le`
- Dependency: [D5/S3/FluidDynamics/Fourier/PeriodicAllenCahnDecay](../../FluidDynamics/Fourier/PeriodicAllenCahnDecay.md)
