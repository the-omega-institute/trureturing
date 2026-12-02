# Pell plateaux for the three-state reset clock

## Abstract

Exact Pell plateaux for the optimal reset gain of the three-state clock.

Let θ = √2 − 1 and let P be the Pell sequence with P₀ = 0, P₁ = 1 and Pₖ₊₂ = 2Pₖ₊₁ + Pₖ. The clock starts at its reset profile (0, 1, 1). Its optimal reset gain after n unmarked steps and the final mark is the minimum of 1 and the distances of jθ to the integers for 1 ≤ j ≤ n. The mark alone has gain 1.

**Theorem 1.1 (The exact gain on each Pell plateau).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PellClockRate.optimalGain_eq_pell_plateau`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PellClockRate.optimalGain_eq_pell_plateau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all natural numbers k and n with Pₖ₊₁ ≤ n < Pₖ₊₂, the optimal reset gain is θ raised to the power k + 1. The one-mark segment has length n + 1, so its corresponding physical interval is Pₖ₊₁ < n + 1 ≤ Pₖ₊₂. Below the next Pell denominator, best approximation gives every positive prefix distance the lower bound θ raised to the power k + 1. The prefix at Pₖ₊₁ attains that bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PellClockRate.optimalGain_eq_pell_plateau`
- Dependency: [D5/S1/Words/Mechanical/SilverSlopeAbelianPellArithmetic](../../../../../S1/Words/Mechanical/SilverSlopeAbelianPellArithmetic.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61DiminishingClock](Q61DiminishingClock.md)
