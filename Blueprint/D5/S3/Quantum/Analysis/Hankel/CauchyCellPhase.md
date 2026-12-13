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

**Theorem 1.3 (The circle field is Bochner integrable).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The sum of the norms of the rank-one terms is the alias mass. On the half-open phase chart the geometric mass formula bounds this sum by a constant at each positive cell width.

**Theorem 1.4 (The trace-norm phase mean is positive).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The signed field is nonzero at every phase, including the equal-trace phase. The integrable norm has positive integral on the probability circle.

**Theorem 1.5 (The trace-norm phase mean is below two).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_lt_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_lt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The geometric alias mass has mean one. The continuous reference also has mass one. A positive alias at each phase overlaps the reference mixture at nearby frequencies. This gives a strict bound after integrating.

**Theorem 1.6 (The phase mean tends to two at zero width).**

Lean statement: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_tendsto_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_tendsto_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Finite-product crossover for the order-two Cauchy contrast*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/9998#issuecomment-7633126011>.

*Commentary.*

The absolute trace gives a lower bound of two minus twice the phase mean of the alias mass clipped at one. The clipped mass is bounded by one and tends to zero at every positive phase, so the lower bound tends to two by dominated convergence.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_coe`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellCircleField_integrable`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.equalCellOscillation_periodic`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_lt_two`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_pos`
- Truth anchor: `D5/S3/Quantum/Analysis/Hankel/CauchyCellPhase.profile_tendsto_two`
- Dependency: [D5/S3/Quantum/Analysis/Hankel/CauchyCellEndpointProbe](CauchyCellEndpointProbe.md)
