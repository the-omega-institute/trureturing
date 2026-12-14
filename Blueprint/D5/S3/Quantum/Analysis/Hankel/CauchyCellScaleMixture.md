# Scale mixture for the equal-cell Cauchy field

## Abstract

Scale mixture for the equal-cell Cauchy field

**Theorem 1.1 (The signed scale identity holds at all positive widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.density_scale_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.density_scale_mixture` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Appendix H gives the mixture for increasing widths. Commuting the convolution and solving the identity gives the reversed ordering. Equal widths give an atom weight of one. The two-rate Fourier owner supplies the scalar convolution.

**Theorem 1.2 (Positive exponential widths define probability measures).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.exponentialMeasure_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.exponentialMeasure_probability` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The mass is the integral of the normalized causal density.

**Theorem 1.3 (The duration law and the positive ray have the same null sets).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.exponentialMeasure_ae_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.exponentialMeasure_ae_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The causal density is strictly positive on the open ray and vanishes on its complement.

**Theorem 1.4 (The duration integral has its ordinary density form).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.integral_exponentialMeasure_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.integral_exponentialMeasure_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Bochner integration under a measure with density gives integration against the real nonnegative weight.

**Theorem 1.5 (Exponential averages exist at every output phase).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.modulatedPhaseSample_exponential_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.modulatedPhaseSample_exponential_integrable` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

In the Appendix H argument, the geometric bound controls the one-sided alias series and the compressed projection integral gives the other part. Circle representatives transport the bound to all phases.

**Theorem 1.6 (The physical circle field satisfies the signed scale identity at positive widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.equalCellCircleField_scale_mixture`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.equalCellCircleField_scale_mixture` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

In the Appendix H argument, the causal density identity transfers to both the alias sum and the continuous compression. The atom and modulated delay integral give the exact field for either ordering. Increasing widths give the convex mixture used to compare the profiles.

**Theorem 1.7 (The larger width obeys the convex bound from the phase average).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.profile_le_scale_average`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.profile_le_scale_average` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

For 0<a≤b, the profile at b is bounded by a/b times the profile at a plus 1−a/b times the phase average of the trace norm of the width-a field after averaging it under the width-b exponential law. The pointwise triangle inequality applied to the signed field identity gives this bound.

**Theorem 1.8 (The equal-cell Cauchy mean is antitone for positive widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.profile_antitoneOn`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.profile_antitoneOn` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The atom has unchanged trace norm and the finite-measure phase estimate bounds the delay component. Their weights sum to one.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.density_scale_mixture`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.equalCellCircleField_scale_mixture`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.exponentialMeasure_ae_iff`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.exponentialMeasure_probability`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.integral_exponentialMeasure_eq`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.modulatedPhaseSample_exponential_integrable`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.profile_antitoneOn`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellScaleMixture.profile_le_scale_average`
- Dependency: [D5/S3/Analytic/Fourier/ExponentialWindowComparison](../../../Analytic/Fourier/ExponentialWindowComparison.md)
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseAveraging](CauchyCellPhaseAveraging.md)
