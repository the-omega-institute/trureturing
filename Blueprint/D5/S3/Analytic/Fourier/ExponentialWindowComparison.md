# Exponential weights on the unit window

## Abstract

Exponential spectral weights compare normalized Cauchy kernel norms.

**Theorem 1.1 (A half-line exponential density gives the Cauchy kernel).**

Lean statement: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.kernel_eq_exponential`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ExponentialWindowComparison.kernel_eq_exponential` (`✓ std3`). ∎

*Citation.* S. Rao Jammalamadaka and Tomasz J. Kozubowski (2001). *A Wrapped Exponential Circular Model*. URL: <https://jammalam.faculty.pstat.ucsb.edu/html/Some%20Publications/2001_WrappedExponential_AP%20AcadSci.pdf>.

*Commentary.*

For λ > 0, equation (5) gives the density λ exp(−λu) for u > 0, and equation (6) gives its characteristic function φ(t) = (1 − it/λ)⁻¹ for all real t. For A > 0, set λ = 2/A and t = x − y. The combined exponent has coefficient −λ + it with negative real part, so integration gives the reciprocal Cauchy kernel.

**Theorem 1.2 (The causal exponential density is integrable).**

Lean statement: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.causalDensity_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ExponentialWindowComparison.causalDensity_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive-rate exponential has an integrable restriction to the positive half-line. Extending that density by zero gives an integrable function on the whole line.

**Theorem 1.3 (The causal exponential densities have an explicit convolution).**

Lean statement: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.causalDensity_convolution`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ExponentialWindowComparison.causalDensity_convolution` (`✓ std3`). ∎

*Citation.* Edmond Levy (2022). *On the density for sums of independent exponential, Erlang and gamma variates*. DOI: [10.1007/s00362-021-01256-x](https://doi.org/10.1007/s00362-021-01256-x). URL: <https://link.springer.com/article/10.1007/s00362-021-01256-x>.

*Commentary.*

The two-rate case of Levy’s formula gives the half-line convolution. The Lean proof integrates between the two endpoints and retains the exact value zero at the origin. The scale identity uses inverse-width rates.

**Theorem 1.4 (Cauchy integral on the unit window).**

Lean statement: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.windowOperator_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ExponentialWindowComparison.windowOperator_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bounded operator on complex L2 with measure dx/2 on [-1,1] acts almost everywhere by integrating the kernel (1-i*A*(x-y)/2)^(-1) against that measure.

**Theorem 1.5 (Fourier energy and operator norm).**

Lean statement: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.spectralWindowValue_eq_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ExponentialWindowComparison.spectralWindowValue_eq_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For A > 0, the norm equals the supremum over unit vectors of the positive-frequency Fourier energies weighted by the exponential density of rate 2/A. The Laplace representation of the kernel and Fubini give its positive quadratic form.

**Theorem 1.6 (Strict norm comparison).**

Lean statement: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.window_operator_strict_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/ExponentialWindowComparison.window_operator_strict_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < A < B, multiplying the norm at A by A/B gives a strict lower bound on the norm at B, and the norm at A gives a strict upper bound. The Fourier profiles are bounded by one and have total integral pi by Plancherel. Comparing the exponential weights away from zero gives the lower bound. The mixture identity for exponential densities and the integral bound on translated profiles give the upper bound.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.causalDensity_convolution`
- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.causalDensity_integrable`
- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.kernel_eq_exponential`
- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.spectralWindowValue_eq_norm`
- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.windowOperator_apply`
- Truth anchor: `D5/S3/Analytic/Fourier/ExponentialWindowComparison.window_operator_strict_comparison`
- Dependency: [D5/S3/Weil/ZetaGamma/FormCore/LineFourier](../../Weil/ZetaGamma/FormCore/LineFourier.md)
