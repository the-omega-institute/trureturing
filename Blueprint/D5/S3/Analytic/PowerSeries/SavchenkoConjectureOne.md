# Savchenko’s finite-section summability conjecture

## Abstract

A full equivalence between weighted finite-section root summability and a coefficient moment at unit mass.

**Definition 1.1 (Unbounded positive support).**

Lean statement: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.HasUnboundedSupport`

*Formalization.* `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.HasUnboundedSupport` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* S. V. Savchenko (2026). *On finite sections of power series and infinite non-negative matrices*. URL: <https://arxiv.org/abs/2612.17583v1>.

*Commentary.*

Every natural index has a strictly larger index with positive coefficient. For a nonnegative sequence indexed by the naturals, this is equivalent to infinitely many positive coefficients.

**Definition 1.2 (First positive coefficient).**

Lean statement: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.firstPositive`

*Formalization.* `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.firstPositive` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* S. V. Savchenko (2026). *On finite sections of power series and infinite non-negative matrices*. URL: <https://arxiv.org/abs/2612.17583v1>.

*Commentary.*

The least index with positive coefficient is m. The zero-extension hypothesis f₀ = 0 puts m ≥ 1.

**Definition 1.3 (Finite-section root displacement).**

Lean statement: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.theta`

*Formalization.* `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.theta` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* S. V. Savchenko (2026). *On finite sections of power series and infinite non-negative matrices*. URL: <https://arxiv.org/abs/2612.17583v1>.

*Commentary.*

For n ≥ m under the theorem’s hypotheses, 1 + θₙ is the unique nonnegative solution of ∑_{k=1}ⁿ fₖ xᵏ = 1 and is strictly greater than 1. The finite section is strictly increasing on the nonnegative reals. Its value at 1 is strictly below 1 because there is a positive coefficient past n, and a positive term makes it exceed 1 at a sufficiently large argument. The choice defining θ assigns zero at indices with no positive displacement. Indices below m lie outside the root series.

**Theorem 1.4 (The weighted summability equivalence).**

Lean statement: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.conjecture_one`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.conjecture_one` (`✓ std3`). ∎

*Resolves.* `Problems/savchenko-2026-finite-section-summability` (proved) by `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.conjecture_one`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"savchenko-2026-finite-section-summability","declaration_gid":"D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.conjecture_one","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* S. V. Savchenko (2026). *On finite sections of power series and infinite non-negative matrices*. URL: <https://arxiv.org/abs/2612.17583v1>.

*Commentary.*

Let fₖ ≥ 0 for k ≥ 1, with infinitely many positive coefficients and summable total mass at most 1. Lean sets f₀ = 0, and the moment and coefficient mass both start at 1. For each real α ≥ 0, the series of nᵅ θₙ over n ≥ m converges if and only if the mass is 1 and the series of k^(α+1) fₖ over k ≥ 1 converges. This includes α = 0, where the right-hand condition is a finite first moment at unit mass.

Put dₙ = 1 − ∑_{k=1}ⁿ fₖ and Sₙ = ∑_{0≤i<n} dᵢ. Expanding the finite-section equation gives m fₘ θₙ ≤ dₙ ≤ θₙ Sₙ. The upper inequality gives Sₙ₊₁ ≤ (1 + θₙ) Sₙ. Summability of the weighted displacements implies unweighted summability and bounds Sₙ by Sₘ exp(∑_{n≥m} θₙ). Consequently the deficits are summable, so they tend to zero and the mass is 1.

At unit mass each deficit is the coefficient tail. Interchanging the nonnegative sums for the weighted deficits gives the inner weight ∑_{1≤n<k} nᵅ. For k ≥ 2, it is bounded above and below by positive constant multiples of k^(α+1). These bounds give the moment in the forward direction. In reverse, the moment bounds the weighted deficits and the lower deficit estimate uses m fₘ > 0 to bound the weighted root series.

## References

- Truth anchor: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.HasUnboundedSupport`
- Truth anchor: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.conjecture_one`
- Truth anchor: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.firstPositive`
- Truth anchor: `D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.theta`
