# Separated zeta ordinates from the triangular pair average

## Abstract

A triangular average of the multiplicity-weighted zero pair sum controls mean-spacing packing.

The existing Montgomery function sums over ordered pairs of positive zero ordinates up to T, including the diagonal and analytic multiplicity. It uses the Lorentz factor 4/(4+d²), the phase α log(T) d and the normalization 2π/(T log T). The frozen riemannHypothesis identifies the complex difference with the imaginary unit times d.`D5/S3/Analytic/Oscillation/MontgomeryWindow``D5/S3/Zeros/GRH`

**Theorem 1.1 (Integrating the uniform estimate).**

Lean statement: `D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking.bounded_triangular_average_of_uniform_pair_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking.bounded_triangular_average_of_uniform_pair_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Use the published upper bound on 0 ≤ α ≤ 1 with fixed nonnegative constants in the two remainder terms. The triangular weight 2(1−α) is nonnegative and bounded by 2. The decaying term exp(−2α log T) has integral at most 1/(2 log T), which cancels the logarithmic factor. The α term and the inverse-square-root remainder have bounded integrals for large T. Lean retains the uniform analytic upper bound as a premise.

**Theorem 1.2 (Packing at the mean-spacing scale).**

Lean statement: `D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking.actual_ordinate_packing_of_bounded_triangular_average`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking.actual_ordinate_packing_of_bounded_triangular_average` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Suppose the triangular average is uniformly bounded at large T. For every sufficiently large R, there are at least s R log R distinct actual ordinates in (R,2R], for some fixed positive s, at pairwise distance at least 1/log R.

At T = 2R the triangular cosine integral gives the nonnegative square sinc(d log(2R)/2)². This factor and the Lorentz weight have uniform positive lower bounds for |d| ≤ 2/log R. The bounded average therefore bounds the weighted count of close ordered pairs by a constant times R log R.

Choose a maximal separated subset of the heights in (R,2R]. Assign each zero to a selected height within 1/log R. Two zeros assigned to the same height are within 2/log R. Cauchy–Schwarz bounds the square of the total multiplicity by the number of centers times the sum of squared fiber masses, which is bounded by the close-pair count. The dyadic count lower bound gives the required number of centers. Canonical exhaustiveness supplies an index for each height.`D5/S3/Weil/ZeroData/CumulativeRvmError`

## References

- Truth anchor: `D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking.actual_ordinate_packing_of_bounded_triangular_average`
- Truth anchor: `D5/S3/Weil/ZeroData/MeanSpacingOrdinatePacking.bounded_triangular_average_of_uniform_pair_upper`
- Dependency: [D5/S3/Analytic/Oscillation/MontgomeryWindow](../../Analytic/Oscillation/MontgomeryWindow.md)
- Dependency: [D5/S3/Weil/ZeroData/CumulativeRvmError](CumulativeRvmError.md)
- Dependency: [D5/S3/Weil/ZeroData/PositiveOrdinateSpectrum](PositiveOrdinateSpectrum.md)
- Dependency: [D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData](UnconditionalCanonicalZeroData.md)
- Narrative reference: [D5/S3/Analytic/Oscillation/MontgomeryWindow](../../Analytic/Oscillation/MontgomeryWindow.md)
- Narrative reference: [D5/S3/Weil/ZeroData/CumulativeRvmError](CumulativeRvmError.md)
- Narrative reference: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
