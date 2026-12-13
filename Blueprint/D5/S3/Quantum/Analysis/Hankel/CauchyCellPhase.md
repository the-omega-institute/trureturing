# The equal-cell Cauchy phase mean

## Abstract

The equal-cell Cauchy phase mean

**Theorem 1.1 (The signed trace-class field has period 2π).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellOscillation_periodic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellOscillation_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

Adding one period shifts every alias index by one. The continuous reference is independent of phase.

**Theorem 1.2 (The circle field recovers the signed field on real representatives).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_coe`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_coe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The periodic lift agrees with the original field at every representative. This identity evaluates the integrand in the phase chart.

**Theorem 1.3 (The circle field is Bochner integrable for positive cell widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The sum of the norms of the rank-one terms is the alias mass. On the half-open phase chart the geometric mass formula bounds this sum by a constant at each positive cell width.

**Theorem 1.4 (The trace-norm phase mean is positive for positive cell widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_pos` (`✓ std3`). ∎

*Citation.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The signed field is nonzero at every phase, including the equal-trace phase. The integrable norm has positive integral on the probability circle.

**Theorem 1.5 (The trace-norm phase mean is below two for positive cell widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_lt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_lt_two` (`✓ std3`). ∎

*Citation.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The geometric alias mass has mean one. The continuous reference also has mass one. A positive alias at each phase overlaps the reference mixture at nearby frequencies. This gives a strict bound after integrating.

**Theorem 1.6 (The phase mean tends to two as the cell width decreases to zero).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_tendsto_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_tendsto_two` (`✓ std3`). ∎

*Citation.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The absolute trace gives a lower bound of two minus twice the phase mean of the alias mass clipped at one. The clipped mass is bounded by one and tends to zero at every positive phase, so the lower bound tends to two by dominated convergence.

**Theorem 1.7 (The phase-averaged trace distance is bounded by twice the density distance).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.circleField_density_dist_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.circleField_density_dist_le` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The positive-frequency aliases tile the real line when integrated over one period. The alias and continuous terms each consume one copy of the density distance.

**Theorem 1.8 (The phase mean obeys the ordered logarithmic bound).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_log_dist_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_log_dist_le` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

The reverse triangle inequality bounds the difference of the means by the averaged trace distance. Combining the field estimate with the density modulus gives the logarithmic bound.

**Theorem 1.9 (The logarithmic bound holds in either order of widths).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_log_dist_le_abs`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_log_dist_le_abs` (`✓ std3`). ∎

*Citation.* loning (2026). *Strict decrease of the exact equal-cell Cauchy profile*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412>.

*Commentary.*

Reversing the widths changes the sign of the logarithm and leaves its absolute value fixed.

**Theorem 1.10 (The phase mean is continuous at every positive width).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_continuousAt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_continuousAt` (`✓ std3`). ∎

*Citation.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The absolute logarithm of the width ratio tends to zero as one width tends to the other.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.circleField_density_dist_le`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_coe`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_integrable`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellOscillation_periodic`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_continuousAt`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_log_dist_le`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_log_dist_le_abs`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_lt_two`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_pos`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_tendsto_two`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellDensityVariation](CauchyCellDensityVariation.md)
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe](CauchyCellEndpointProbe.md)
