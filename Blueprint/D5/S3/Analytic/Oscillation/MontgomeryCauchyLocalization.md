# Exterior Cauchy energy at a positive ordinate cutoff

## Abstract

Unit-window counts control the Cauchy energy outside the Montgomery cutoff.

**Theorem 1.1 (Exterior energy of a finite density sum).**

Lean statement: `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.cauchy_cutoff_exterior_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.cauchy_cutoff_exterior_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Take a positive spectrum with cumulative multiplicity N. Assume A ≥ 1 and N(t + 1) − N(t) ≤ A log(t + 3) for every real t ≥ 0. This counts (t,t + 1]. For every real T ≥ 0 and complex coefficients bounded in norm by the corresponding multiplicities, use all ordinates in (0,T]. At each exterior distance d, group the kernel centers in unit bins starting from that endpoint. The mass in each bin is bounded by a constant times log(T + 3). Consecutive reciprocal differences majorize the inverse-square kernel and telescope to a constant divided by 1 + d. Squaring and integrating bounds the exterior energy by 2(4A/π)² log(T + 3)². This bound holds simultaneously for every coefficient family with magnitudes bounded by the multiplicities, including a center exactly at T.

**Theorem 1.2 (The error in replacing pair energy by an interior integral).**

Lean statement: `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.montgomery_sub_cauchy_cutoff_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.montgomery_sub_cauchy_cutoff_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

For each real T > 1 and real y, use the multiplicity times the phase exp(i y γ) as the coefficient of the density 1/(π(1 + (t − γ)²)). The whole-line squared norm times 2π is the Lorentz pair sum. It equals the normalized Montgomery value at α = y/log(T) multiplied by T log(T)/(2π). Its difference from 2π times the energy on [0,T] equals 2π times the exterior energy. This difference lies between zero and 2π times 2(4A/π)² log(T + 3)².`D5/S3/Fourier/Concentration/CauchyPairEnergy``D5/S3/Analytic/Oscillation/MontgomeryWindow`

For classical zeta zeros, the frozen riemannHypothesis theorem in D5.S3.Zeros.GRH gives the real Cauchy denominator and the canonical local count supplies the unit-window hypothesis. The estimate concerns the inclusive finite cutoff. Replacing the interior integrand by the sum over all signed ordinates and estimating the resulting explicit formula require additional bounds.`D5/S3/Zeros/GRH``D5/S3/Weil/ZeroData/ZetaSpectrumLocalCount`

## References

- Truth anchor: `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.cauchy_cutoff_exterior_energy`
- Truth anchor: `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.montgomery_sub_cauchy_cutoff_energy`
- Dependency: [D5/S3/Analytic/Asymptotics/DirichletPolynomialMeanSquare](../Asymptotics/DirichletPolynomialMeanSquare.md)
- Dependency: [D5/S3/Analytic/Oscillation/MontgomeryWindow](MontgomeryWindow.md)
- Dependency: [D5/S3/Fourier/Concentration/CauchyPairEnergy](../../Fourier/Concentration/CauchyPairEnergy.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Packet](../../Weil/ZeroData/CenteredLi/Packet.md)
- Narrative reference: [D5/S3/Analytic/Oscillation/MontgomeryWindow](MontgomeryWindow.md)
- Narrative reference: [D5/S3/Fourier/Concentration/CauchyPairEnergy](../../Fourier/Concentration/CauchyPairEnergy.md)
- Narrative reference: [D5/S3/Weil/ZeroData/ZetaSpectrumLocalCount](../../Weil/ZeroData/ZetaSpectrumLocalCount.md)
- Narrative reference: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
