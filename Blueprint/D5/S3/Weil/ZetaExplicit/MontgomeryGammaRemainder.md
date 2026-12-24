# Local value of the digamma multiplier

## Abstract

The Montgomery Gamma integral has a uniform centered remainder.

**Theorem 1.1 (Uniform remainder for the Gamma integral).**

Lean statement: `D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder.centered_gamma_integral_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder.centered_gamma_integral_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

For every scale x ≥ 1 and real height t, the Gamma term in the Montgomery formula differs from g(t)/x by at most one absolute constant, where g(r) is the real part of the digamma function at 1/4 + ir/2 minus log π. The bound is the integral over the real line of (8 + log(1 + 2|u|))/(1 + u²), divided by π.

With measure dr/(2π), Fourier inversion gives the value of the test at zero, exp(−|log x|). The scale assumption x ≥ 1 gives 1/x, including x = 1. For 0 < x < 1 the value instead equals x. Subtracting the local value divided by x centers the integrand at t in the stated scale range.

The Binet bound gives a uniform error at most 4 when the real digamma value is replaced by the log of the argument norm. The triangle inequality bounds the ratios of those norms by 1 + 2|r − t|, in either direction. The resulting increment estimate times the exact Cauchy envelope is integrable after translating by t.`D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula`

The estimate controls the Gamma summand of the explicit formula uniformly in x and t. The pole evaluations, reflected prime term and full energy asymptotic involve further estimates.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder.centered_gamma_integral_bound`
- Dependency: [D5/S3/Weil/Mertens/Cryptids/DigammaBinet/Foundation](../Mertens/Cryptids/DigammaBinet/Foundation.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula](MontgomeryFullFormula.md)
- Narrative reference: [D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula](MontgomeryFullFormula.md)
