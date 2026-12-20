# Montgomery pair correlation on the unit frequency band

## Abstract

The actual Montgomery pair correlation has a uniform upper bound on the unit band.

**Theorem 1.1 (Uniform upper bound for the actual zeta zeros).**

Lean statement: `D5/S3/Weil/ZetaExplicit/MontgomeryUnitBandUpper.actual_montgomery_unit_band_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/MontgomeryUnitBandUpper.actual_montgomery_unit_band_upper` (`✓ std3`). ∎

*Citation.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

The sum F(α,T) runs over ordered pairs of nontrivial zeta zeros with ordinates γ and γ′ in (0,T]. An ordinate of analytic multiplicity m contributes with weight m in each entry. Each pair contributes cos(α log T (γ − γ′)) multiplied by 4/(4 + (γ − γ′)²), and the total is multiplied by 2π/(T log T).

There is an absolute positive constant C such that F(α,T) ≤ C(1 + log T exp(−2α log T)) for T ≥ 2 and 0 ≤ α ≤ 1. The endpoints of the frequency interval are included.

The frozen riemannHypothesis identifies the real part of each nontrivial zero with 1/2. Reindexing by the canonical enumeration preserves the analytic multiplicities. The centered zero sum in the explicit formula is the full signed sum of Lemma 4 multiplied by exp(−it log x). This phase has unit modulus. The sum of Lemma 4 uses numerator 2, giving a factor 2π relative to the sum of unit Cauchy densities.`D5/S3/Zeros/GRH``D5/S3/Analytic/Oscillation/MontgomeryCauchyInterior`

With x = exp(α log T), the four squared component norms are integrable on [0,T]. The forward prime estimate contributes at scale T log T. The pole estimate gives an integrated bound of order x. The reflected prime series and the centered Gamma estimate give bounds of order T/x² and T(1 + log²(T+2)/x²), respectively.`D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula``D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy``D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder``D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection`

If Z is the integral over [0,T] of the squared norm of the full signed sum of Lemma 4, localization gives |(T log T) F/(2π) − Z/(2π)| ≤ D log³(T+3) for a positive constant D. Thus the error in (T log T) F is bounded by 2πD log³(T+3). The inequality log³(T+3) ≤ 108 T log T for T ≥ 2 absorbs this error after division by T log T.

Theorem 1 and equations (1.1)–(1.4) of the cited paper give a stronger uniform asymptotic as T tends to infinity. On any bounded range 2 ≤ T ≤ M, the finite zero count at M also bounds the pair sum. The proof here uses a square norm inequality for the four terms. A formal proof of the leading asymptotic and separate cross-term estimates remain open.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/MontgomeryUnitBandUpper.actual_montgomery_unit_band_upper`
- Dependency: [D5/S3/Analytic/Oscillation/MontgomeryCauchyInterior](../../Analytic/Oscillation/MontgomeryCauchyInterior.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy](MontgomeryForwardPrimeEnergy.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder](MontgomeryGammaRemainder.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection](MontgomeryPoleReflection.md)
- Narrative reference: [D5/S3/Analytic/Oscillation/MontgomeryCauchyInterior](../../Analytic/Oscillation/MontgomeryCauchyInterior.md)
- Narrative reference: [D5/S3/Weil/ZetaExplicit/MontgomeryForwardPrimeEnergy](MontgomeryForwardPrimeEnergy.md)
- Narrative reference: [D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula](MontgomeryFullFormula.md)
- Narrative reference: [D5/S3/Weil/ZetaExplicit/MontgomeryGammaRemainder](MontgomeryGammaRemainder.md)
- Narrative reference: [D5/S3/Weil/ZetaExplicit/MontgomeryPoleReflection](MontgomeryPoleReflection.md)
- Narrative reference: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
