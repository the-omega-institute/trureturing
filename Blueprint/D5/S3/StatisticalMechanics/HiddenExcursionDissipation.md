# Hidden dissipation at fixed observed dynamics

## Abstract

The exact dissipation range for a stationary excursion observer and a fixed jump activity.

Short-time cross-correlations constrain stationary entropy production even when the observation identifies microscopic states. For an oscillatory eigenfunction, stationary flux aggregation also preserves the eigenfunction equation. At fixed support size and positive coherence, any sequence approaching the Ma, Zhang and Gu bound has a regular-ring limit and disk factor one. A fixed disk factor below one therefore gives a positive gap above the published bound.

**Theorem 1.1 (Exact entropy-production range).**

Lean statement: `D5/S3/StatisticalMechanics/HiddenExcursionDissipation.fixed_observer_and_activity`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/HiddenExcursionDissipation.fixed_observer_and_activity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Guilherme Fiusa; Jann van der Meer; Tan Van Vu; Vivek Wadhia; Natalia Ares; Gabriel T. Landi; Pedro E. Harunari (2026). *Thermodynamic inference from excursions into hidden states: theory and quantum-dot experiment*. URL: <https://arxiv.org/abs/2611.37763v1>.

*Commentary.*

A stationary three-state cycle admits a five-state lift that replaces one state by a hidden triangle. The stationary distribution projects to the original law, the matrix exponential intertwines the observation for every time, and microscopic jump activity stays fixed. At total hidden exit rate κ, tuning the logarithmic forward-to-reverse rate ratio changes the hidden-cycle affinity and attains every finite entropy-production rate at or above the coarse rate. The finite-state jump-process interpretation identifies the projected excursion paths. An observer that assigns counts to the coarse edges has the same count and duration law throughout the family.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/HiddenExcursionDissipation.fixed_observer_and_activity`
- Dependency: [D5/S3/StatisticalMechanics/CrossCorrelationActivityBoundRefutation](CrossCorrelationActivityBoundRefutation.md)
- Dependency: [D5/S3/StatisticalMechanics/MarkovMpembaTripletRefutation](MarkovMpembaTripletRefutation.md)
