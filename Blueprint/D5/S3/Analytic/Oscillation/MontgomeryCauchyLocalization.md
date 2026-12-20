# Exterior Cauchy energy at a positive ordinate cutoff

## Abstract

Unit-window counts control the Cauchy energy outside the Montgomery cutoff.

**Theorem 1.1 (Exterior energy of a finite density sum).**

Lean statement: `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.cauchy_cutoff_exterior_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.cauchy_cutoff_exterior_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Use a positive spectrum with multiplicity bounded by a logarithm in each unit window. At every distance d from either endpoint, group the kernel centers in unit bins starting from that endpoint. The mass in each bin is bounded by a constant times log(T + 3). Consecutive reciprocal differences majorize the inverse-square kernel and telescope to a constant divided by 1 + d. Squaring and integrating gives an exterior bound of order log(T + 3)². This bound holds simultaneously for every coefficient family with magnitudes bounded by the multiplicities, including a center exactly at T.

**Theorem 1.2 (The error in replacing pair energy by an interior integral).**

Lean statement: `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.montgomery_sub_cauchy_cutoff_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Oscillation/MontgomeryCauchyLocalization.montgomery_sub_cauchy_cutoff_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Choose each coefficient as its multiplicity times the phase exp(i y γ). The whole-line squared norm times 2π is the unnormalized Lorentz pair sum. Its difference from 2π times the energy on [0,T] lies between zero and a constant times log(T + 3)².`D5/S3/Fourier/Concentration/CauchyPairEnergy``D5/S3/Analytic/Oscillation/MontgomeryWindow`

For classical zeta zeros, the frozen critical-line theorem gives the real Cauchy denominator and the canonical local count supplies the unit-window hypothesis. The estimate concerns the inclusive finite cutoff. Replacing the interior integrand by the sum over all signed ordinates and estimating the resulting explicit formula require additional bounds.`D5/S3/Zeros/GRH``D5/S3/Weil/ZeroData/ZetaSpectrumLocalCount`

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
