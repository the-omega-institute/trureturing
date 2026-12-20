# The Montgomery poles and reflected prime series

## Abstract

Two contributions to the full Montgomery formula attain their norm bounds at zero height.

**Theorem 1.1 (An attained envelope for the pole pair).**

Lean statement: `D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection.pole_pair_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection.pole_pair_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

For real t and x ≥ 1, let h be the paper Fourier transform of the shifted exponential test. The norm of h(i/2) + h(−i/2) is at most 2(√x + 1/√x)/(t² + 3/4). Equality holds at t = 0.

Translation and modulation reduce the transform on the closed half-strip to the tilted exponential integral from ExponentialStripSampling. The denominators at the two poles are t² + 3/4 ∓ it. Their common real part gives the lower bound on their moduli. The numerators have amplitudes 2/√x and 2√x, with a common oscillatory factor of unit modulus. At zero height both values are positive reals, with denominator 3/4.

**Theorem 1.2 (The attained bound for the reflected prime series).**

Lean statement: `D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection.reflected_prime_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection.reflected_prime_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

For real t and x ≥ 1 the norm of the full reflected prime series is at most Re(−ζ′(3/2)/ζ(3/2))/x. The series has coefficient Λ(n)/(x n√n) and phase exp(it log n) for n ≥ 1. At t = 0 the norm equals the bound.

The phases have unit modulus, and the coefficients are nonnegative. At zero height all coefficients have the same phase. The identity n^(3/2) = n√n identifies the coefficient sum with the von Mangoldt Dirichlet series at 3/2 divided by x. The logarithmic derivative formula gives the value of the unscaled series. The term with index zero vanishes.

The pole and reflected prime bounds control two terms of the full explicit formula, which subtracts the reflected prime series. The complete mean-square asymptotic also requires the forward prime and Gamma terms and control of the cross terms.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection.pole_pair_bound`
- Truth anchor: `D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection.reflected_prime_bound`
- Dependency: [D5/S3/Weil/ZetaExplicit/ExponentialStripSampling](ExponentialStripSampling.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula](MontgomeryFullFormula.md)
