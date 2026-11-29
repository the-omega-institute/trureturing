# SeparatedTranslateNorms

## Abstract

Norm estimates and exact absolute mass of separated translates.

**Theorem 1.1 (Weighted norm defect).**

Lean statement: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.weighted_norm_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Measure/SeparatedTranslateNorms.weighted_norm_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For finitely many integrable functions and pairwise disjoint measurable windows, the absolute-mass defect is at most twice the sum of the exterior absolute masses weighted by the absolute values of the coefficients.

**Theorem 1.2 (Exact mass of separated translates).**

Lean statement: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_of_separated_translates`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_of_separated_translates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For a finite family of real Schwartz profiles with measurable windows that are pairwise disjoint after translation, take real endpoint coefficients of absolute value at most one. If the initial translated mixture has absolute mass at most N and the final coefficient-weighted mass minus twice the total exterior mass is at least N, some parameter in [0,1] gives translated absolute mass exactly N. Twice the total exterior mass bounds the absolute-mass defect along the segment. Each off-diagonal product integral is bounded by the two exterior masses weighted by the opposite profile's supremum seminorm.

**Theorem 1.3 (Exact mass with small cross terms).**

Lean statement: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_with_small_cross_terms`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_with_small_cross_terms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For finite real Schwartz families and endpoint coefficients of absolute value at most one, assume the initial coefficient-weighted absolute mass is at most N and the final one is strictly above N. For any positive tolerance, one positive position spacing gives exact mass N at some parameter in [0,1], bounds the absolute-mass defect uniformly on the segment, and bounds the product integrals of distinct translates for the main and auxiliary families by the tolerance.

**Theorem 1.4 (Exact mass with uniform quadratic estimates).**

Lean statement: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_with_uniform_quadratic_estimates`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_with_uniform_quadratic_estimates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For finite real Schwartz families and endpoint coefficients of absolute value at most one, assume the initial coefficient-weighted absolute mass is at most N and the final one is strictly above N. For any positive tolerance, one positive position spacing gives exact mass N at some parameter in [0,1] and keeps the squared integrals of the main and auxiliary mixtures within that tolerance of their diagonal sums throughout the segment.

**Theorem 1.5 (Thermal packet profile estimate).**

Lean statement: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.thermal_packet_profile_estimate`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Measure/SeparatedTranslateNorms.thermal_packet_profile_estimate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For k positive, N ≥ 1, E > 0, A > 0, s > 0 and κ ≥ 0, assume 1/s + sκ/k ≤ E/2. The real Schwartz profiles have thermal absolute mass one and packet absolute mass above 2N − 1, squared integrals A/s and A, and summed directional-derivative squared integrals 2A/s² and 2Aκ. A finite translated mixture with weights 1 − t/2 and t/(2k) for some t in [0,1] has exact absolute mass N, positive squared integral, and summed directional-derivative squared integral less than 2 E times its squared integral.

## References

- Truth anchor: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_of_separated_translates`
- Truth anchor: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_with_small_cross_terms`
- Truth anchor: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.exact_mass_with_uniform_quadratic_estimates`
- Truth anchor: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.thermal_packet_profile_estimate`
- Truth anchor: `D5/S3/Analytic/Measure/SeparatedTranslateNorms.weighted_norm_defect`
